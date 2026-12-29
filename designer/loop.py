"""The design loop: understand problem statement, confirm, design, judge, repair if needed."""

import json
import re
from datetime import datetime

from . import judge as lean

MAX_ATTEMPTS = 4
MAX_ASSETS = 20


class Stopped(Exception):
    """The run ended without an accepted design."""


def spec_problem(spec):
    """Return why a spec cannot be used, or None."""
    if spec["problem"]:
        return spec["problem"]
    names = [group["name"] for group in spec["groups"]]
    if not spec["assets"] or not names:
        return "There are no assets or no groups."
    if len(spec["assets"]) > MAX_ASSETS:
        return f"This version supports at most {MAX_ASSETS} assets."
    if len(set(names)) != len(names):
        return "Two groups have the same name."
    for asset in spec["assets"]:
        if asset["group"] not in names:
            return f"{asset['name']} is in an unknown group: {asset['group']}."
    for group in spec["groups"]:
        size = sum(asset["group"] == group["name"] for asset in spec["assets"])
        if not 0 <= group["budget"] <= size:
            return f"Cannot pick {group['budget']} of {size} in {group['name']}."
    return None


def rules(spec):
    """Turn a confirmed spec into the numbers Lean uses."""
    names = [group["name"] for group in spec["groups"]]
    return {
        "groups": [names.index(asset["group"]) for asset in spec["assets"]],
        "budgets": [group["budget"] for group in spec["groups"]],
    }


def run(request, llm, confirm, report=lambda event, data: None):
    """Design a mixer for a request and return a record of the whole run."""
    spec = llm.understand(request)
    problem = spec_problem(spec)
    if problem:
        raise Stopped(f"I can't use that request: {problem}")
    if not confirm(spec):
        raise Stopped("You said the rules were wrong. Try rewording the request.")

    fixed = rules(spec)  # The AI cannot change these after you confirm them.
    assets = [{"position": i, "name": a["name"]} for i, a in enumerate(spec["assets"])]
    brief = {**fixed, "assets": assets, "wishes": spec["wishes"]}
    record = {"request": request, "model": llm.name, "spec": spec, "attempts": []}
    lean.build()
    for number in range(1, MAX_ATTEMPTS + 1):
        answer = llm.design(brief, record["attempts"])
        design = {**fixed, "start": answer["start"], "pairs": answer["pairs"]}
        attempt = {
            "design": design,
            "reasoning": answer["reasoning"],
            "verdict": lean.judge(design),
        }
        record["attempts"].append(attempt)
        report("attempt", {"number": number, **attempt})
        if attempt["verdict"]["accepted"]:
            break
    record["accepted"] = record["attempts"][-1]["verdict"]["accepted"]
    return record


def save(record, root=lean.ROOT):
    """Save the run. If it was accepted, also write its certificate and have Lean check it."""
    words = re.findall(r"[a-z0-9]+", record["request"].lower())[:6]
    name = "_".join([datetime.now().strftime("%Y%m%d_%H%M%S"), *words])
    paths = {}
    if record["accepted"]:
        path = root / "certificates" / f"{name}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(lean.certificate(record["attempts"][-1]["design"]), encoding="utf-8")
        lean.check_certificate(path)
        paths["certificate"] = path
        record = {**record, "certificate": f"certificates/{path.name}"}
    path = root / "runs" / f"{name}.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    paths["run"] = path
    return paths
