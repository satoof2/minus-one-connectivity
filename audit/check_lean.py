"""Run the Lean generator on JSON endpoints and replay its output with check.py."""
import argparse
import json
from pathlib import Path
import subprocess

from check import check, endpoints


def generate(case, lake):
    rows, cols, layers = endpoints(case)
    declarations = []
    for name in ("X", "Y"):
        data = json.dumps(case[name])
        declarations.append(
            f"def {name} : Table {rows} {cols} {layers} := fun i j k => "
            f"({data} : List (List (List Int)))[i.val]![j.val]![k.val]!"
        )
    source = "\n".join([
        "import Connectivity",
        "open MinusOne MinusOne.Prefix",
        *declarations,
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 8000000",
        "def path := (Connectivity.generate (x := X) (y := Y)",
        "  (by unfold Nonnegative; native_decide) (by unfold Nonnegative; native_decide)",
        "  (by unfold SameMargins; native_decide)).val",
        "#eval path.map (fun m => [m.row.pos.val, m.row.neg.val, m.col.pos.val,",
        "  m.col.neg.val, m.layer.pos.val, m.layer.neg.val])",
    ])
    output = subprocess.check_output(
        [lake, "env", "lean", "--stdin"], input=source, text=True,
        cwd=Path(__file__).resolve().parents[1] / "lean",
    )
    moves = []
    for row in json.loads(output):
        sign = 1
        indices = []
        for a, b in zip(row[::2], row[1::2]):
            if a > b:
                sign = -sign
            indices.extend(sorted((a, b)))
        moves.append([*indices, sign])
    return moves


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    case = json.loads(args.case.read_text())
    moves = generate(case, args.lake)
    print(f"OK: {len(moves)} basic moves, minimum {check(case, moves)}")
