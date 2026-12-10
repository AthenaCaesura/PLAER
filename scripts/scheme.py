"""The PLAER scheme: what a paper is. Every paper is checked against it whenever it
is opened or built, so a paper that does not follow it is refused, with the reasons.

    examples/<Name>/Paper.md          the paper: Markdown, with Lean in ```lean blocks
    examples/<Name>/Statements.lean   generated from the paper; never edited
    examples/<Name>/proofs/*.lean     proofs, attached with `-- proof:` lines

The rules are listed in docs/scheme.md, and each one is checked here.
"""
from __future__ import annotations

import re

import paper
from project import ROOT, Project

DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(def|abbrev|structure|class|inductive|latex_notation)\s+(\S+)", re.M)


def registered(project: Project) -> bool:
    """Whether the paper's folder is a root of a Lean library in lakefile.toml."""
    text = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    parent = project.folder.parent.relative_to(ROOT).as_posix()
    for library in text.split("[[lean_lib]]")[1:]:
        source = re.search(r'^srcDir\s*=\s*"([^"]*)"', library, re.M)
        roots = re.search(r"^roots\s*=\s*\[(.*)\]", library, re.M)
        if source and roots and source.group(1).rstrip("/") == parent:
            if project.folder.name in re.findall(r'"([^"]*)"', roots.group(1)):
                return True
    return False


def problems(project: Project, blocks: list[paper.Block] | None = None) -> list[str]:
    """Every way the paper breaks the scheme; none if it follows it."""
    found = []
    name = project.folder.name
    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name):
        found.append(f"The paper's folder, {name}, names its Lean module: use a capitalized "
                     "name such as Primes.")
    if project.paper.name != "Paper.md":
        found.append("The paper must be called Paper.md.")
    if not registered(project):
        found.append(f"{name} is not registered with Lean. Create papers with "
                     "`python plaer.py new`, which registers them in lakefile.toml.")
    if blocks is None:
        blocks = paper.parse(project.paper.read_text(encoding="utf-8"))
    lean = [block for block in blocks if block.kind == "lean"]
    if not lean or not re.match(r"\s*import\s", lean[0].text):
        found.append("The paper's first Lean block must hold its imports.")
    elif not paper.imports_first(blocks):
        found.append("Every import must be in the first Lean block, before all other Lean.")
    if name != "Dictionary" and lean and "import Dictionary.Statements" not in lean[0].text:
        found.append("The paper must import Dictionary.Statements, the definitions every "
                     "box's LaTeX is read through.")
    for block in lean:
        for kind, declared in DECLARATION.findall(block.text):
            if not declared.startswith(name + "."):
                found.append(f"{kind} {declared} (line {block.line}): name it {name}.{declared.split('.')[-1]}, "
                             f"in the paper's own namespace {name}.")
        for number, line in enumerate(block.text.split("\n"), block.line):
            match = paper.PROOF_LINE.match(line)
            if match and not (match.group(1).startswith("proofs/") and match.group(1).endswith(".lean")
                              and ".." not in match.group(1)):
                found.append(f"Line {number}: a proof file is a .lean file in the paper's proofs/ "
                             f"folder, such as proofs/Main.lean, not {match.group(1)}.")
    return found


def check(project: Project, blocks: list[paper.Block] | None = None) -> None:
    """Refuse a paper that does not follow the scheme."""
    found = problems(project, blocks)
    if found:
        raise SchemeError("This paper does not follow the PLAER scheme (see docs/scheme.md):\n\n"
                          + "\n".join("- " + p for p in found))


class SchemeError(ValueError):
    """The paper breaks the PLAER scheme."""
