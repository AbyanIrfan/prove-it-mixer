"""Command line: python -m portfolio runs/<saved run>.json"""

import argparse
import json
import sys
from pathlib import Path

from designer import judge

from . import market, qaoa

DISCLAIMER = (
    "This is one isolated run on past data, made to demonstrate the method. "
    "It is not a recommendation of what to invest in."
)


def names(choice, tickers):
    return [ticker for bit, ticker in zip(choice, tickers) if bit]


def main():
    parser = argparse.ArgumentParser(prog="portfolio")
    parser.add_argument("run", type=Path, help="a saved designer run")
    parser.add_argument("--q", type=float, default=0.5, help="how much risk counts (default 0.5)")
    parser.add_argument("--depth", type=int, default=3, help="QAOA rounds (default 3)")
    parser.add_argument("--years", type=float, default=2, help="years of prices (default 2)")
    parser.add_argument("--synthetic", action="store_true", help="use made-up prices, offline")
    args = parser.parse_args()

    record = json.loads(args.run.read_text(encoding="utf-8"))
    design = record["attempts"][-1]["design"]
    judge.build()
    if not judge.judge(design)["accepted"]:  # Ask Lean again instead of trusting the file.
        print("Lean did not approve this mixer, so it will not be simulated.")
        return 1
    tickers = [asset["name"] for asset in record["spec"]["assets"]]
    if args.synthetic:
        data = market.synthetic(tickers)
    else:
        data = market.load(tickers, args.years)

    print(f"Assets: {', '.join(tickers)}\nPrices: {data.source} {data.start} {data.end}".rstrip())
    print(f"Simulating QAOA at depth {args.depth}...")
    result = qaoa.solve(design, data.returns, data.covariance, args.q, args.depth)

    print(f"\nBest of all {result['valid_choices']} valid choices: {', '.join(names(result['best'], tickers))}")
    print(f"QAOA's most likely choice: {', '.join(names(result['most_likely'], tickers))}")
    columns = [result["qaoa"], result["mixer_only"], result["guessing"]]
    print(f"\n{'':28}{'QAOA':>12}{'mixer only':>12}{'guessing':>12}")
    print(f"{'Chance of the best choice':28}" + "".join(f"{c['chance_of_best']:12.1%}" for c in columns))
    print(f"{'Approximation ratio':28}" + "".join(f"{c['approximation_ratio']:12.3f}" for c in columns))
    print(f"Chance of breaking a budget: {result['chance_off_budget']:.1e}")
    print(f"\n{DISCLAIMER}")

    # No returns, covariances or costs are saved here.
    saved = {
        "run": args.run.name,
        "tickers": tickers,
        "prices": {"source": data.source, "start": data.start, "end": data.end},
        "q": args.q,
        **result,
        "disclaimer": DISCLAIMER,
    }
    path = judge.ROOT / "results" / args.run.name
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(saved, indent=2) + "\n", encoding="utf-8")
    print(f"Saved the result: {path.relative_to(judge.ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
