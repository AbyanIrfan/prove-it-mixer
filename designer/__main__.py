"""Command line: python -m designer "Pick 2 of 4 tech stocks and 1 of 3 energy stocks" """

import argparse
import os
import sys

from dotenv import load_dotenv

from . import judge, llm, loop


def confirm(spec):
    print("\nHere is what I understood:")
    for group in spec["groups"]:
        names = [a["name"] for a in spec["assets"] if a["group"] == group["name"]]
        print(f"  {group['name']}: pick exactly {group['budget']} of {len(names)}: {', '.join(names)}")
    if spec["wishes"]:
        print(f"  Wishes (Lean does not check these): {spec['wishes']}")
    return input("Is that right? [y/n] ").strip().lower() in ("y", "yes")


def report(event, attempt):
    verdict = attempt["verdict"]
    print(f"\nAttempt {attempt['number']}: {attempt['reasoning']}")
    print(f"  start: {''.join(str(bit) for bit in attempt['design']['start'])}")
    print(f"  pairs: {', '.join('-'.join(str(i) for i in p) for p in attempt['design']['pairs'])}")
    print(f"  Lean: {'ACCEPTED' if verdict['accepted'] else 'REJECTED'}")
    for problem in verdict["problems"]:
        print(f"    - {problem['message']}")


def main():
    parser = argparse.ArgumentParser(prog="designer")
    parser.add_argument("request", nargs="?", help="what to pick, in plain English")
    parser.add_argument("--demo", action="store_true", help="scripted run with no AI and no key")
    args = parser.parse_args()
    load_dotenv(judge.ROOT / ".env")

    if args.demo:
        request, client = llm.DEMO_REQUEST, llm.demo()
    elif not args.request:
        parser.error("describe what to pick, or use --demo")
    elif not os.environ.get("ANTHROPIC_API_KEY"):
        parser.error("no ANTHROPIC_API_KEY found. Copy .env.example to .env and add your key")
    else:
        request, client = args.request, llm.Claude()

    print(f"Request: {request}\nDesigner: {client.name}")
    try:
        record = loop.run(request, client, confirm, report)
    except loop.Stopped as stopped:
        print(f"\n{stopped}")
        return 1
    paths = loop.save(record)
    if record["accepted"]:
        print(f"\nLean checked the certificate: {paths['certificate'].relative_to(judge.ROOT)}")
    else:
        print(f"\nNo design passed in {loop.MAX_ATTEMPTS} attempts.")
    print(f"Saved the run: {paths['run'].relative_to(judge.ROOT)}")
    return 0 if record["accepted"] else 1


if __name__ == "__main__":
    sys.exit(main())
