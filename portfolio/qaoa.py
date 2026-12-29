"""QAOA for choosing assets, using a mixer that Lean has approved.

The cost of a choice x is  q * x' S x - m' x,  where S is the covariance and m the returns.
Position i of a choice is qubit i.
"""

from itertools import product

import numpy as np
from qiskit import QuantumCircuit
from qiskit.circuit import ParameterVector
from qiskit.circuit.library import XXPlusYYGate
from qiskit.quantum_info import Statevector
from scipy.optimize import minimize


def costs(choices, returns, covariance, q):
    x = np.asarray(choices, dtype=float)
    return q * np.einsum("ci,ij,cj->c", x, covariance, x) - x @ returns


def on_budget(choice, design):
    counts = [0] * len(design["budgets"])
    for bit, group in zip(choice, design["groups"]):
        counts[group] += bit
    return counts == design["budgets"]


def cost_layer(circuit, gamma, returns, covariance, q, scale):
    """Apply exp(-i * gamma * cost / scale), up to a global phase."""
    n = len(returns)
    quadratic = q * np.asarray(covariance) / scale
    linear = -np.asarray(returns) / scale
    # Substitute x = (1 - Z) / 2.
    for i in range(n):
        circuit.rz(2 * gamma * (-(linear[i] + quadratic[i].sum()) / 2), i)
        for j in range(i + 1, n):
            circuit.rzz(2 * gamma * quadratic[i, j] / 2, i, j)


def mixer_layer(circuit, beta, pairs):
    """Swap gates with c = cos(beta) and s = -i sin(beta) in the Lean model."""
    for i, j in pairs:
        circuit.append(XXPlusYYGate(2 * beta), [i, j])


def build(design, returns, covariance, q, depth, scale):
    """`depth` rounds of cost and mixer, to be applied to the equal mix of valid choices."""
    gammas, betas = ParameterVector("gamma", depth), ParameterVector("beta", depth)
    circuit = QuantumCircuit(len(design["start"]))
    for gamma, beta in zip(gammas, betas):
        cost_layer(circuit, gamma, returns, covariance, q, scale)
        mixer_layer(circuit, beta, design["pairs"])
    return circuit, [*gammas, *betas]


def tune(loss, depth, tries, rng, use_cost=True):
    """Find good angles one round at a time, so a deeper circuit never does worse."""
    gammas, betas = np.zeros(0), np.zeros(0)
    for rounds in range(1, depth + 1):
        gammas, betas = np.append(gammas, 0), np.append(betas, 0)  # A new round that does nothing.

        def unpack(angles):
            return (angles[:rounds], angles[rounds:]) if use_cost else (gammas * 0, angles)

        kept = np.concatenate([gammas, betas]) if use_cost else betas
        best, best_loss = kept, loss(*unpack(kept))
        for attempt in range(tries):
            guess = kept + rng.normal(0, 0.1, len(kept)) if attempt == 0 else rng.uniform(-1.6, 1.6, len(kept))
            found = minimize(
                lambda angles: loss(*unpack(angles)),
                guess,
                method="COBYLA",
                options={"maxiter": 100 * rounds + 100, "rhobeg": 0.4},
            )
            if found.fun < best_loss:
                best, best_loss = found.x, found.fun
        gammas, betas = unpack(best)
    return gammas, betas


def solve(design, returns, covariance, q=0.5, depth=3, tries=4, seed=1):
    """Tune the angles in simulation and compare with checking every valid choice."""
    n = len(design["start"])
    # Row r is the choice at state index r, because qubit 0 is the lowest bit.
    everything = np.array([bits[::-1] for bits in product((0, 1), repeat=n)])
    valid = np.array([on_budget(choice, design) for choice in everything.tolist()])
    cost = costs(everything, returns, covariance, q)
    best, worst = cost[valid].min(), cost[valid].max()
    spread = worst - best or 1.0

    # Start from an equal mix of every valid choice (a Dicke state in each group), so QAOA begins
    # with exactly the odds of guessing. Starting from one choice would allow a shortcut: at 90
    # degrees the mixer only shuffles bits, and could land on the answer without using the cost.
    start = Statevector(valid / np.sqrt(valid.sum()))
    circuits = [build(design, returns, covariance, q, rounds, spread) for rounds in range(1, depth + 1)]

    def odds(gammas, betas):
        circuit, parameters = circuits[len(gammas) - 1]
        angles = dict(zip(parameters, [*gammas, *betas]))
        return start.evolve(circuit.assign_parameters(angles)).probabilities()

    def loss(gammas, betas):
        return (odds(gammas, betas) @ cost - best) / spread

    winners = valid & np.isclose(cost, best, rtol=0, atol=1e-12)

    def score(chance):
        return {
            "chance_of_best": float(chance[winners].sum()),
            "approximation_ratio": float((worst - chance @ cost) / spread),
        }

    chance = odds(*tune(loss, depth, tries, np.random.default_rng(seed)))
    # The mixer alone can shift the odds, so measure what the cost gate really adds.
    mixer_only = odds(*tune(loss, depth, tries, np.random.default_rng(seed), use_cost=False))
    order = np.argsort(-chance)
    return {
        "depth": depth,
        "valid_choices": int(valid.sum()),
        "best": everything[np.flatnonzero(winners)[0]].tolist(),
        "most_likely": everything[order[0]].tolist(),
        "qaoa": score(chance),
        "mixer_only": score(mixer_only),
        "guessing": score(valid / valid.sum()),
        "chance_off_budget": float(chance[~valid].sum()),
        "top": [
            {"choice": everything[r].tolist(), "chance": float(chance[r])} for r in order[:10] if valid[r]
        ],
    }
