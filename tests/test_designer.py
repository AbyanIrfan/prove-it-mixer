"""These tests use the real Lean judge and a AI that is scripted so no need for an API key."""

import json

import pytest

from designer import judge, llm, loop

GOOD = {
    "groups": [0, 0, 0, 0, 1, 1, 1],
    "budgets": [2, 1],
    "start": [1, 1, 0, 0, 1, 0, 0],
    "pairs": [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6]],
}


@pytest.fixture(scope="module", autouse=True)
def built():
    judge.build()


def kinds(**changes):
    return [p["kind"] for p in judge.judge({**GOOD, **changes})["problems"]]


def test_good_design_is_accepted():
    assert judge.judge(GOOD) == {"accepted": True, "problems": []}


@pytest.mark.parametrize(
    "changes, expected",
    [
        ({"pairs": GOOD["pairs"] + [[3, 4]]}, ["cross_group"]),
        ({"pairs": GOOD["pairs"] + [[3, 9]]}, ["out_of_range"]),
        ({"pairs": GOOD["pairs"] + [[2, 2]]}, ["same_position"]),
        ({"pairs": [[0, 1], [2, 3], [4, 5], [5, 6]]}, ["gap"]),
        ({"pairs": []}, ["gap"]),
        ({"start": [1, 1, 1, 0, 0, 0, 0]}, ["start_budget", "start_budget"]),
        ({"start": [1, 1, 0, 0, 1]}, ["start_length"]),
        ({"start": [2, 0, 0, 0, 1, 0, 0]}, ["unreadable"]),
        ({"pairs": [[0, 1, 2]]}, ["unreadable"]),
        ({"pairs": [[-1, 0]]}, ["unreadable"]),
        ({"budgets": [2]}, ["unknown_group"]),
    ],
)
def test_bad_designs_are_rejected(changes, expected):
    assert set(expected) <= set(kinds(**changes))
    assert not judge.judge({**GOOD, **changes})["accepted"]


def test_loop_repairs_until_lean_accepts(tmp_path):
    record = loop.run(llm.DEMO_REQUEST, llm.demo(), confirm=lambda spec: True)
    found = [[p["kind"] for p in a["verdict"]["problems"]] for a in record["attempts"]]
    assert found == [["cross_group"], ["gap"], []]
    paths = loop.save(record, root=tmp_path)
    assert json.loads(paths["run"].read_text(encoding="utf-8"))["accepted"]
    assert "sorryAx" not in judge.check_certificate(paths["certificate"])

def test_ai_is_told_which_asset_is_at_each_position():
    briefs = []

    class Spy(llm.Scripted):
        def design(self, brief, attempts):
            briefs.append(brief)
            return super().design(brief, attempts)

    demo = llm.demo()
    loop.run("x", Spy(demo._spec, demo._designs), confirm=lambda spec: True)
    assert briefs[0]["assets"][1] == {"position": 1, "name": "tech 2"}


def test_loop_gives_up():
    demo = llm.demo()
    bad = demo._designs[0]
    stubborn = llm.Scripted(demo._spec, [bad] * loop.MAX_ATTEMPTS)
    record = loop.run("x", stubborn, confirm=lambda spec: True)
    assert not record["accepted"]
    assert len(record["attempts"]) == loop.MAX_ATTEMPTS


def test_nothing_runs_without_confirmation():
    with pytest.raises(loop.Stopped):
        loop.run("x", llm.demo(), confirm=lambda spec: False)


def test_impossible_budget_is_caught():
    spec = llm.demo()._spec
    groups = [{"name": "tech", "budget": 5}, {"name": "energy", "budget": 1}]
    assert "Cannot pick 5 of 4" in loop.spec_problem({**spec, "groups": groups})


def test_false_certificate_is_rejected(tmp_path):
    path = tmp_path / "bad.lean"
    path.write_text(judge.certificate({**GOOD, "pairs": [[3, 4]]}), encoding="utf-8")
    with pytest.raises(RuntimeError):
        judge.check_certificate(path)


def test_saved_certificates_still_hold():
    for path in (judge.ROOT / "certificates").glob("*.lean"):
        judge.check_certificate(path)
