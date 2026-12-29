"""The AI side: using a real Claude client and for now, a scripted stand-in for tests and demos."""

import json
import os

DEFAULT_MODEL = "claude-sonnet-5-6"

UNDERSTAND = """You turn an investor's request into groups with exact budgets.

Every asset belongs to exactly one group, and each group has an exact number of assets to pick.
If the request gives only one total, put every asset in a single group.
Use the asset names in the request. If there are none, invent short ones such as "tech 1".
Put any extra preferences, such as "use few swaps", in "wishes", or leave it empty.
Only exact numbers are supported. If the request is unclear, or needs something else such as
"at most 2", explain the problem in one sentence in "problem". Otherwise leave "problem" empty."""

DESIGN = """You design mixers for constrained quantum optimization.

A mixer is a list of swap pairs. Each pair exchanges the bits at two positions, counted from 0.
You are given the group of each position and the number of ones each group must have.

Return:
- "start": a list of 0s and 1s, one per position, that meets every budget.
- "pairs": the swap pairs. Never pair positions from different groups. Within each group, the
  pairs must connect every position to every other, directly or through a path.
- "reasoning": one or two sentences on your choice.

Follow the user's wishes when they do not conflict with these rules. Wishes use asset names, so
look up each asset's position in "assets" first. For example, "stock 2" may be at position 1.
A proof checker judges the design. If earlier attempts were rejected, fix every problem listed."""


def _object(**properties):
    return {
        "type": "object",
        "properties": properties,
        "required": list(properties),
        "additionalProperties": False,
    }


TEXT = {"type": "string"}
INTEGER = {"type": "integer"}

SPEC_SCHEMA = _object(
    assets={"type": "array", "items": _object(name=TEXT, group=TEXT)},
    groups={"type": "array", "items": _object(name=TEXT, budget=INTEGER)},
    wishes=TEXT,
    problem=TEXT,
)

DESIGN_SCHEMA = _object(
    start={"type": "array", "items": INTEGER},
    pairs={"type": "array", "items": {"type": "array", "items": INTEGER}},
    reasoning=TEXT,
)


class Claude:
    """Calls the Claude API. The key comes from ANTHROPIC_API_KEY."""

    def __init__(self):
        import anthropic

        self.name = os.environ.get("PROVE_IT_MODEL") or DEFAULT_MODEL
        self._client = anthropic.Anthropic()

    def _ask(self, system, content, schema):
        response = self._client.messages.create(
            model=self.name,
            max_tokens=8000,
            system=system,
            messages=[{"role": "user", "content": content}],
            output_config={"format": {"type": "json_schema", "schema": schema}},
        )
        if response.stop_reason != "end_turn":
            raise RuntimeError(f"Claude stopped early: {response.stop_reason}")
        return json.loads("".join(b.text for b in response.content if b.type == "text"))

    def understand(self, request):
        return self._ask(UNDERSTAND, request, SPEC_SCHEMA)

    def design(self, brief, attempts):
        content = json.dumps({"brief": brief, "rejected_attempts": attempts}, indent=2)
        return self._ask(DESIGN, content, DESIGN_SCHEMA)


class Scripted:
    """Replays fixed answers. It uses no AI, so it needs no key."""

    name = "scripted demo (no AI)"

    def __init__(self, spec, designs):
        self._spec = spec
        self._designs = list(designs)

    def understand(self, request):
        return self._spec

    def design(self, brief, attempts):
        return self._designs[len(attempts)]


DEMO_REQUEST = "Pick 2 of 4 tech stocks and 1 of 3 energy stocks."


def demo():
    """Two mistakes, then a good design."""
    start = [1, 1, 0, 0, 1, 0, 0]
    return Scripted(
        spec={
            "assets": [{"name": f"tech {i}", "group": "tech"} for i in range(1, 5)]
            + [{"name": f"energy {i}", "group": "energy"} for i in range(1, 4)],
            "groups": [{"name": "tech", "budget": 2}, {"name": "energy", "budget": 1}],
            "wishes": "",
            "problem": "",
        },
        designs=[
            {
                "start": start,
                "pairs": [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6]],
                "reasoning": "Connect all seven assets in one line.",
            },
            {
                "start": start,
                "pairs": [[0, 1], [2, 3], [4, 5], [5, 6]],
                "reasoning": "Remove the swap between tech and energy.",
            },
            {
                "start": start,
                "pairs": [[0, 1], [1, 2], [2, 3], [4, 5], [5, 6]],
                "reasoning": "Connect each group in its own line.",
            },
        ],
    )
