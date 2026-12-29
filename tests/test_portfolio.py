"""These tests use made-up prices, so they need no network."""

from datetime import date

import numpy as np
import pytest
from qiskit import QuantumCircuit
from qiskit.quantum_info import Statevector

from portfolio import market, qaoa

DESIGN = {
    "groups": [0, 0, 0, 0, 1, 1, 1],
    "budgets": [2, 1],
    "start": [1, 0, 1, 0, 1, 0, 0],
    "pairs": [[0, 1], [1, 2], [2, 3], [3, 0], [4, 5], [5, 6], [6, 4]],
}
TICKERS = ["AAPL", "MSFT", "NVDA", "AVGO", "XOM", "CVX", "COP"]


def random_state(n, seed=3):
    rng = np.random.default_rng(seed)
    psi = rng.normal(size=2**n) + 1j * rng.normal(size=2**n)
    return psi / np.linalg.norm(psi)


def test_statistics_match_a_hand_calculation():
    prices = np.array([[100 * 1.01**d, 50 * (1.02 if d % 2 else 1.0)] for d in range(41)])
    returns, covariance = market.statistics(prices)
    assert returns[0] == pytest.approx(0.01 * 252)
    assert covariance[0] == pytest.approx([0, 0], abs=1e-12)
    up, down = 0.02, 1 / 1.02 - 1
    assert returns[1] == pytest.approx((up + down) / 2 * 252)
    assert covariance[1, 1] == pytest.approx(((up - down) / 2) ** 2 * 40 / 39 * 252)


@pytest.mark.parametrize("bad", [np.nan, 0.0, -1.0])
def test_bad_prices_are_refused(bad):
    prices = np.full((40, 2), 100.0)
    prices[5, 1] = bad
    with pytest.raises(ValueError):
        market.statistics(prices)


def test_prices_are_downloaded_once_and_cached(tmp_path, monkeypatch):
    calls = []

    def fake(tickers, start, end):
        calls.append(tickers)
        return 100 + np.random.default_rng(0).uniform(0, 1, (60, len(tickers)))

    monkeypatch.setattr(market, "DATA", tmp_path / "data")
    monkeypatch.setattr(market, "download", fake)
    first = market.load(["A", "B"], today=date(2026, 12, 29))
    second = market.load(["A", "B"], today=date(2026, 12, 29))
    assert len(calls) == 1
    assert np.array_equal(first.covariance, second.covariance)
    assert (first.start, first.end) == ("2024-12-29", "2026-12-29")


def test_download_keeps_ticker_order(monkeypatch):
    import pandas as pd
    import yfinance

    days = pd.date_range("2026-01-01", periods=3)
    columns = pd.MultiIndex.from_product([["Close"], ["AAPL", "XOM"]])
    table = pd.DataFrame([[1.0, 9.0], [2.0, 8.0], [np.nan, 7.0]], index=days, columns=columns)
    monkeypatch.setattr(yfinance, "download", lambda *a, **k: table)
    assert market.download(["XOM", "AAPL"], None, None).tolist() == [[9, 1], [8, 2]]
    with pytest.raises(RuntimeError, match="FAKE"):
        market.download(["AAPL", "FAKE"], None, None)


def test_mixer_gate_matches_the_lean_model():
    """Lean: equal bits stay put, and different bits become c * psi(x) + s * psi(swap x)."""
    beta, psi = 0.37, random_state(3)
    circuit = QuantumCircuit(3)
    qaoa.mixer_layer(circuit, beta, [[0, 2]])
    actual = Statevector(psi).evolve(circuit).data
    for x in range(8):
        first, last = x & 1, (x >> 2) & 1
        swapped = (x & 0b010) | (first << 2) | last
        expected = psi[x] if first == last else np.cos(beta) * psi[x] - 1j * np.sin(beta) * psi[swapped]
        assert actual[x] == pytest.approx(expected)


def test_cost_layer_is_the_cost_function():
    data, psi = market.synthetic(["A", "B", "C", "D"]), random_state(4)
    circuit = QuantumCircuit(4)
    qaoa.cost_layer(circuit, 0.9, data.returns, data.covariance, 0.5, scale=0.3)
    actual = Statevector(psi).evolve(circuit).data
    choices = [[(r >> i) & 1 for i in range(4)] for r in range(16)]
    cost = qaoa.costs(choices, data.returns, data.covariance, 0.5)
    expected = np.exp(-1j * 0.9 * cost / 0.3) * psi
    assert abs(np.vdot(expected, actual)) == pytest.approx(1)


def test_no_shuffling_shortcut():
    """At 90 degrees the mixer only shuffles bits, which must not beat guessing."""
    data = market.synthetic(TICKERS)
    circuit, parameters = qaoa.build(DESIGN, data.returns, data.covariance, 0.5, 2, 1.0)
    choices = [[(r >> i) & 1 for i in range(7)] for r in range(128)]
    valid = np.array([qaoa.on_budget(choice, DESIGN) for choice in choices])
    start = Statevector(valid / np.sqrt(valid.sum()))
    angles = dict(zip(parameters, [0, 0, np.pi / 2, np.pi / 2]))
    odds = start.evolve(circuit.assign_parameters(angles)).probabilities()
    assert odds[valid] == pytest.approx(1 / 18)


def test_qaoa_stays_on_budget_and_improves_with_depth():
    data = market.synthetic(TICKERS)
    one, two = (
        qaoa.solve(DESIGN, data.returns, data.covariance, depth=depth, tries=2) for depth in (1, 2)
    )
    assert one["valid_choices"] == 18
    assert one["chance_off_budget"] < 1e-12 and two["chance_off_budget"] < 1e-12
    ratios = [r["approximation_ratio"] for r in (one["guessing"], one["qaoa"], two["qaoa"])]
    assert ratios == sorted(ratios) and ratios[-1] <= 1 + 1e-9
