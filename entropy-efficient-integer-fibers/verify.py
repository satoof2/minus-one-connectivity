"""Recompute the three experiment tables in a temporary directory."""
import json
from pathlib import Path
from shutil import copytree
from subprocess import run
import sys
from tempfile import TemporaryDirectory

src = Path(__file__).resolve().parent / "experiments"
with TemporaryDirectory() as scratch:
    dest = copytree(src, Path(scratch) / "experiments")
    for rel in ["rank-two-sections10/09-assets/check.py",
                "toric-cones10/09-assets/check.py",
                "toric-cones-audit10/10-assets/check.py",
                "rank-two-sections10/10-assets/run.py"]:
        script = dest / rel
        output = script.with_name("results.json")
        reference = json.loads(output.read_text())
        output.unlink()
        run([sys.executable, str(script)], check=True)
        measured = json.loads(output.read_text())
        if script.name == "run.py":
            for data in (reference, measured):
                for key in ("python", "platform"):
                    data.pop(key)
                for row in data["rows"]:
                    for key in ("prep_ms", "iteration_us", "sample_ms"):
                        row.pop(key)
        if measured != reference:
            raise ValueError("Reproduction mismatch: " + rel)
        print("Verified", rel, flush=True)
