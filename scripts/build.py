"""Build a paper's read-only copy, and check every attached proof.

    python plaer.py build examples/Fermat
"""
from __future__ import annotations

import argparse
import subprocess
import sys

import scheme
from document import LeanRejected, build_state, build_statements
from package_document import package_document
from project import ROOT, load_project
from toolchain import lean_environment


def prepare_dependencies(project) -> None:
    """First run only: resolve dependencies and fetch Mathlib's prebuilt files."""
    lake, environment = lean_environment(project)

    def run(*arguments):
        print("+", " ".join(str(a) for a in arguments), flush=True)
        subprocess.run(arguments, cwd=ROOT, env=environment, check=True)

    if not (ROOT / "lake-manifest.json").exists():
        run(lake, "update")
    cache = ROOT / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/FieldTheory/Finite/Basic.olean"
    if not cache.exists():
        run(lake, "exe", "cache", "get")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("paper", nargs="?", help="A Paper.md or its folder (default: $PLAER_PROJECT)")
    parser.add_argument("--project", help=argparse.SUPPRESS)   # the older spelling
    args = parser.parse_args()
    try:
        project = load_project(args.paper or args.project)
        scheme.check(project)
        prepare_dependencies(project)
        print(f"Compile {project.paper.relative_to(ROOT)} with Lean", flush=True)
        state = build_state(project, run_proofs=True, log=lambda line: print(line, flush=True))
        build_statements(project)   # the offline checker files import the compiled paper
    except LeanRejected as error:
        sys.exit(f"Lean rejected the paper:\n\n{error}")
    except ValueError as error:
        sys.exit(str(error))
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
    page = package_document(project, state)
    # The built page is a read-only copy. The paper itself, editable, is served.
    print(f"Read-only copy: {page}", flush=True)
    print(f"To edit the paper and check its proofs: python plaer.py open {project.folder.relative_to(ROOT)}", flush=True)


if __name__ == "__main__":
    main()
