"""Share the pinned and isolated Aeneas runtime with the older WHIR checks."""

from pathlib import Path
import runpy
import subprocess

ROOT = Path(__file__).resolve().parents[2]
KERNELS = runpy.run_path(str(ROOT / "scripts/check-hayate-kernels.py"))
IMPORTS = "".join(f"import {module}\n" for module in KERNELS["RUNTIME"])


def check(lean, backend_lib, *modules):
    lib = backend_lib or KERNELS["prepare_backend"](ROOT / "build/aeneas-probe", lean.parent)
    mounted = KERNELS["mounted"]
    log = lean.parent / "lean.log"
    with log.open("w") as output:
        result = subprocess.run(
            [ROOT / "scripts/in-container", "bash", "-euc",
             'export LEAN_NUM_THREADS=5; lib=$1; proof=$2; shift 2; '
             'lake build "$@"; project=$(lake env printenv LEAN_PATH); '
             'LEAN_PATH="$lib:$project" lean -s65536 -DwarningAsError=true "$proof"',
             "_", mounted(lib), mounted(lean), *["FormalProof4FHE.HasteBoots." + m for m in modules]],
            stdout=output, stderr=subprocess.STDOUT,
        )
    text = log.read_text()
    if result.returncode:
        print(text, end="")
        raise SystemExit(result.returncode)
    return text
