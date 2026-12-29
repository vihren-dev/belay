"""Verify the documented relational API against each declaration's compiled type and owner."""

import difflib
from pathlib import Path
import subprocess

PUBLIC = {
    "Keys": "Keys.position Keys.chooseMod",
    "Keys.Laws": "Keys.choose_complete Keys.labels_prefix",
    "Order.Page": "Order.cut Order.cut_eq Order.windowPage",
    "Order": "Order.Peers.ways Order.Peers.mix Order.Peers.perm Order.Peers.base Order.Peers.bound Order.Peers.arrange",
    "Order.Laws": "Order.structural Order.structural_eq Order.realize_compute Order.Peers.sorted "
                  "Order.Peers.complete Order.Peers.arrange_view Order.Peers.legal Order.Peers.arrange_iff",
}


def driver() -> str:
    """Ask the pinned compiler to print the types and reject a mere re-export."""
    lines = ["import Lean", "import BelayRelational.Order.Laws", "open Belay.Relational"]
    for module, names in PUBLIC.items():
        lines.append(f'#eval IO.println "## BelayRelational.{module}\\n\\n```text"')
        lines.extend(f"#check {name}" for name in names.split())
        lines.append('#eval IO.println "```\\n"')
        refs = ",".join("``" + name for name in names.split())
        lines.append(f"""run_cmd do
  let env ← Lean.getEnv
  for name in [{refs}] do
    let some idx := env.getModuleIdxFor? name | throwError "absent declaration {{name}}"
    unless env.header.moduleNames[idx.toNat]! == `BelayRelational.{module} do
      throwError "expected {{name}} in BelayRelational.{module}"
""")
    return "\n".join(lines)


def check_signatures(lean: str, document: Path) -> None:
    """Catch accidental changes to binders and owners. The specification is editable in the same PR."""
    result = subprocess.run([lean, "-DwarningAsError=true", "--stdin"], input=driver(), text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=45)
    if result.returncode:
        raise ValueError(result.stdout)
    frozen = document.read_text()
    expected = frozen[frozen.index("## BelayRelational."):]
    if result.stdout.split() != expected.split():
        diff = difflib.unified_diff(expected.splitlines(), result.stdout.splitlines(),
                                    fromfile=str(document), tofile="Lean", lineterm="")
        raise ValueError("Public signature mismatch\n" + "\n".join(diff))
    print("All 21 public extension signatures and defining modules match the specification")
