"""Expected returns and covariance from past prices.

Values are cached in data/, which git ignores. They are never written to results.
"""

import json
from dataclasses import dataclass
from datetime import date, timedelta
from pathlib import Path

import numpy as np

TRADING_DAYS = 252
DATA = Path(__file__).resolve().parent.parent / "data"


@dataclass
class Market:
    tickers: list[str]
    source: str
    start: str
    end: str
    returns: np.ndarray  # Annual expected return of each asset.
    covariance: np.ndarray  # Annual covariance between assets.


def statistics(prices):
    """Annual mean and covariance of simple daily returns. Rows are days, columns are assets."""
    prices = np.asarray(prices, dtype=float)
    if prices.ndim != 2 or len(prices) < 30:
        raise ValueError("Need at least 30 days of prices.")
    if not np.all(np.isfinite(prices)) or np.any(prices <= 0):
        raise ValueError("Every price must be a positive number.")
    daily = prices[1:] / prices[:-1] - 1
    return daily.mean(axis=0) * TRADING_DAYS, np.cov(daily, rowvar=False) * TRADING_DAYS


def download(tickers, start, end):
    """Daily closing prices, adjusted for splits and dividends."""
    import yfinance

    table = yfinance.download(tickers, start=start, end=end, auto_adjust=True, progress=False)
    if table is None or table.empty:
        raise RuntimeError("Yahoo Finance returned no prices. Try again in a few minutes.")
    close = table["Close"].reindex(columns=tickers)
    missing = [t for t in tickers if close[t].isna().all()]
    if missing:
        raise RuntimeError(f"No prices found for: {', '.join(missing)}. Are these real tickers?")
    return close.dropna().to_numpy()  # Keep only days when every asset has a price.


def load(tickers, years=2, today=None):
    """Market statistics up to today, from the local cache or Yahoo Finance."""
    end = today or date.today()
    start = end - timedelta(days=round(365.25 * years))
    path = DATA / f"{'-'.join(tickers)}_{start}_{end}.json"
    if path.exists():
        saved = json.loads(path.read_text(encoding="utf-8"))
        returns, covariance = np.array(saved["returns"]), np.array(saved["covariance"])
    else:
        returns, covariance = statistics(download(tickers, start, end))
        path.parent.mkdir(exist_ok=True)
        saved = {"returns": returns.tolist(), "covariance": covariance.tolist()}
        path.write_text(json.dumps(saved), encoding="utf-8")
    return Market(tickers, "Yahoo Finance", str(start), str(end), returns, covariance)


def synthetic(tickers, seed=7):
    """Made-up prices for tests and offline runs."""
    rng = np.random.default_rng(seed)
    n = len(tickers)
    shared = rng.normal(0, 0.008, (504, 1))
    daily = rng.uniform(0.0002, 0.0012, n) + shared + rng.normal(0, 0.012, (504, n))
    returns, covariance = statistics(100 * np.cumprod(1 + daily, axis=0))
    return Market(tickers, "synthetic (not real prices)", "", "", returns, covariance)
