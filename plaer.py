"""PLAER: one command for everything you do with a paper.

    python plaer.py new Primes --title "Facts about primes"   create a paper, and open it
    python plaer.py open examples/Primes                      open a paper to read, edit and check
    python plaer.py build examples/Primes                     make its shareable, read-only copy
    python plaer.py check examples/Primes                     check it follows the PLAER scheme

A paper is always opened with `open`: that is the page where its Lean can be
edited and its proofs checked. `build` makes a read-only copy for sharing, which
says so at its top. Every command checks the paper against the PLAER scheme
(docs/scheme.md) first, and refuses a paper that does not follow it.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "scripts"))

import scheme  # noqa: E402
from project import ROOT, load_project  # noqa: E402


def command_new(args) -> None:
    import new
    try:
        created = new.create(args.name, args.title or args.name)
    except ValueError as error:
        sys.exit(str(error))
    print(f"Created {created.parent.relative_to(ROOT)}", flush=True)
    if args.no_open:
        print(f"Open it with: python plaer.py open {created.parent.relative_to(ROOT)}")
        return
    command_open(argparse.Namespace(paper=str(created), port=args.port, no_browser=args.no_browser))


def command_open(args) -> None:
    from serve import serve
    try:
        project = load_project(args.paper)
    except ValueError as error:
        sys.exit(str(error))
    serve(project, args.port, browser=not args.no_browser)


def command_build(args) -> None:
    sys.exit(subprocess.call([sys.executable, str(ROOT / "scripts" / "build.py"), args.paper]))


def command_check(args) -> None:
    try:
        project = load_project(args.paper)
    except ValueError as error:
        sys.exit(str(error))
    found = scheme.problems(project)
    if found:
        sys.exit("This paper does not follow the PLAER scheme (see docs/scheme.md):\n\n"
                 + "\n".join("- " + p for p in found))
    print(f"{project.folder.relative_to(ROOT)} follows the PLAER scheme.")


def main() -> None:
    parser = argparse.ArgumentParser(prog="plaer.py", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True, metavar="new | open | build | check")

    new = commands.add_parser("new", help="create a paper, and open it")
    new.add_argument("name", help="the paper's folder and Lean namespace, capitalized, such as Primes")
    new.add_argument("--title", help="the paper's title (default: the name)")
    new.add_argument("--port", type=int, default=8767)
    new.add_argument("--no-open", action="store_true", help="only create the paper")
    new.add_argument("--no-browser", action="store_true", help="serve it without opening a browser")
    new.set_defaults(run=command_new)

    open_ = commands.add_parser("open", help="open a paper to read, edit and check")
    open_.add_argument("paper", help="the paper's folder, such as examples/Primes")
    open_.add_argument("--port", type=int, default=8767)
    open_.add_argument("--no-browser", action="store_true", help="serve it without opening a browser")
    open_.set_defaults(run=command_open)

    build = commands.add_parser("build", help="make a paper's shareable, read-only copy")
    build.add_argument("paper", help="the paper's folder, such as examples/Primes")
    build.set_defaults(run=command_build)

    check = commands.add_parser("check", help="check a paper follows the PLAER scheme")
    check.add_argument("paper", help="the paper's folder, such as examples/Primes")
    check.set_defaults(run=command_check)

    args = parser.parse_args()
    args.run(args)


if __name__ == "__main__":
    main()
