# prove-it-mixer

I wanted to create an interesting project that combines LEAN, AI, and Quantum Computing! So after doing some research I decided to create this. A prove-it-mixer for portfolio optimization.

Machine-checked safety proofs for constrained quantum optimization, written in Lean 4.

Many optimization problems have a hard rule, such as "pick exactly 3 of these 10 assets". Some versions of the Quantum Approximate Optimization Algorithm (QAOA) keep that rule by using *XY mixers*, which exchange pairs of bits instead of flipping single bits. This project proves that they do.

## What is proved

`qaoa_feasible`: if a state starts with exactly `B` bits set, it stays that way after any sequence of cost and XY gates. This is true for any number of bits, and any circuit depth and any choice of swap pairs.

| Lean name | Meaning |
|---|---|
| `State` | One amplitude per bitstring |
| `Gate` | A cost gate or an XY gate |
| `Feasible B` | Every bitstring without exactly `B` ones has amplitude zero |
| `weight_swap` | Swapping two bits keeps the number of ones |
| `gate_feasible` | One gate keeps a state feasible |
| `qaoa_feasible` | A whole circuit keeps a state feasible |

`qaoa_groupFeasible` extends this to several groups, such as "2 of 4 tech assets and 1 of 3 energy assets". Every group stays on budget as long as each swap stays inside one group. `Groups.lean` also includes a swap across groups that keeps the total but breaks both budgets.

`check` takes a list of swap pairs and either finds no problem or reports the first bad pair: out of range, a position swapped with itself, or a swap across groups. `check_sound` proves that if it finds no problem, every circuit built from those pairs keeps every group on budget.

`findGap` looks for two positions in the same group with no path of swaps between them. `checks_reach` proves that if `check` and `findGap` both find no problem, swaps can turn any on-budget choice into any other.

## AI designer (v0.5)

Describe what to pick in natural language. The LLM turns it into rules, you confirm them, and the LLM proposes a mixer. Lean accepts it or explains what is wrong, and the LLM tries again. `accept_certified` proves that an accepted design starts on budget, never breaks a budget, and can reach every valid choice.

```
uv run python -m designer --demo
```

The demo is scripted and needs no API key. For real runs, copy `.env.example` to `.env` and add an LLM key (this repo used anthropic).

## Real data and simulation (v0.6)

`portfolio` computes returns and covariance from Yahoo Finance prices, then simulates QAOA in Qiskit with a mixer Lean has approved. The values stay on your computer in `data/`, which git ignores.

```
uv run python -m portfolio runs/<saved run>.json
```

Results at depth 3 with q = 0.5, on prices from 2024-12-29 to 2026-12-29:

| Rule | | QAOA | Mixer only | Guessing |
|---|---|---|---|---|
| 2 of 4 tech, 1 of 3 energy | Chance of the best choice | 58.8% | 3.8% | 5.6% |
| | Approximation ratio | 0.939 | 0.549 | 0.481 |
| Any 3 of 7 | Chance of the best choice | 1.0% | 1.5% | 2.9% |
| | Approximation ratio | 0.791 | 0.605 | 0.540 |

In the second case QAOA did better than guessing on average, but found the single best choice less often. These problems are small enough to solve by checking every choice. The simulation is exact, with no noise.

This is one isolated run on past data, made to demonstrate the method. It is not a recommendation of what to invest in.

## What is not proved
It is also important to mention what isn't proved through this project, for now. But these can be worked on and improved upon.

- That the gates are unitary. The XY coefficients can be any values.
- Anything about solution quality or hardware noise.
- That the Qiskit code matches this model. A test compares the swap gate with it, but a test is not a proof.
- That QAOA finds the best choice. Reachability says a series of swaps exists, not that a given depth and set of angles will get there.
- That the AI understood the request or followed extra wishes. You confirm the rules, and wishes are not checked.

The mathematics is well known. This project formalizes it.

## Build

Install [Lean 4](https://lean-lang.org/install/), then run:

```
lake build --wfail
```

`--wfail` treats warnings as errors, so an unfinished proof (`sorry`) fails the build. CI runs the same check on every push.

## Roadmap

- [x] v0.1: one budget
- [x] v0.2: several groups, each with its own budget
- [x] v0.3: a checker that accepts or rejects swap pairs
- [x] v0.4: reachability of every valid choice
- [x] v0.5: an AI designer whose mixers Lean must approve
- [x] v0.6: real market data and Qiskit simulation
- [ ] Later: more assets, and noisy simulation with Qiskit Aer


## Acknowledgments

Proofs were developed with help from Claude and are checked by Lean. The project was inspired by Kol, Ben-Shahar, Sulimany and Englund, [A Machine-Verified Proof of a Quantum-Optimization Conjecture](https://arxiv.org/abs/2606.29687). It shares no code with their library.