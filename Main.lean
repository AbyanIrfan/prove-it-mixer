import Lean.Data.Json
import ProveItMixer.Design

/-!
# Command-line judge

Reads a design as JSON from standard input and writes a verdict as JSON.
-/

open Lean

/-- The JSON form of a design. `start` is a list of zeros and ones. -/
structure DesignInput where
  groups : List Nat
  budgets : List Nat
  start : List Nat
  pairs : List (List Nat)
  deriving FromJson

def DesignInput.toDesign (input : DesignInput) : Except String Design := do
  let start ← input.start.mapM fun
    | 0 => pure false
    | 1 => pure true
    | b => throw s!"start may only contain 0 and 1, but it contains {b}"
  let pairs ← input.pairs.mapM fun
    | [i, j] => pure (i, j)
    | p => throw s!"each pair needs exactly two positions, but one has {p.length}"
  return { groups := input.groups, budgets := input.budgets, start, pairs }

def Issue.message : Issue → String
  | .outOfRange i j => s!"Pair ({i}, {j}) uses a position that does not exist."
  | .samePosition i => s!"Pair ({i}, {i}) swaps a position with itself."
  | .crossGroup i j => s!"Pair ({i}, {j}) swaps across two groups, which can break both budgets."

def Design.Problem.message : Design.Problem → String
  | .unknownGroup k => s!"Group {k} has no budget."
  | .startLength got want => s!"The start has {got} bits, but there are {want} positions."
  | .startBudget k got want => s!"The start picks {got} from group {k}, but its budget is {want}."
  | .badPair issue => issue.message
  | .gap i j => s!"Positions {i} and {j} are in the same group, but no path of swaps joins them."

def Design.Problem.kind : Design.Problem → String
  | .unknownGroup .. => "unknown_group"
  | .startLength .. => "start_length"
  | .startBudget .. => "start_budget"
  | .badPair (.outOfRange ..) => "out_of_range"
  | .badPair (.samePosition ..) => "same_position"
  | .badPair (.crossGroup ..) => "cross_group"
  | .gap .. => "gap"

def main : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  let parsed : Except String Design := do
    let json ← Json.parse text
    let input : DesignInput ← fromJson? json
    input.toDesign
  match parsed with
  | .error message =>
    IO.eprintln s!"Could not read the design: {message}"
    return 2
  | .ok design =>
    let problems := design.problems.map fun p =>
      Json.mkObj [("kind", p.kind), ("message", p.message)]
    IO.println (Json.mkObj [("accepted", design.accept), ("problems", Json.arr problems.toArray)]).compress
    return 0
