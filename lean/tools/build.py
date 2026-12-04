"""Build the complete Lean proof in batches on a machine with limited parallel capacity."""
import argparse
import subprocess
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]

def build(lake, targets):
    subprocess.run([lake, "build", *targets], cwd=PROJECT, check=True)

def build_batches(lake, modules, jobs):
    for start in range(0, len(modules), jobs):
        build(lake, modules[start:start + jobs])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--lake", default="lake", help="Path to the Lake executable")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    build(args.lake, ["Gomoku.Batch:dynlib", "Gomoku.Incremental:dynlib", "Gomoku.Shared:dynlib"])
    build_batches(args.lake, [
        "Gomoku.G2:dynlib", "Gomoku.G5:dynlib", "Gomoku.AdjacentCover:dynlib",
        "Gomoku.Orbit11:dynlib", "Gomoku.Orbit20:dynlib", "Gomoku.Orbit21:dynlib",
        "Gomoku.Orbit30:dynlib",
    ], args.jobs)
    build(args.lake, ["Gomoku.Completion:dynlib", "Gomoku.Archive:dynlib"])
    directory = PROJECT / "Gomoku" / "Leaves"
    for pattern in ("S[0-9][0-9][0-9].lean", "Group[0-9][0-9].lean"):
        modules = [f"Gomoku.Leaves.{p.stem}:dynlib" for p in sorted(directory.glob(pattern))]
        build_batches(args.lake, modules, args.jobs)
    build(args.lake, [])

if __name__ == "__main__":
    main()

