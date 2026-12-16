#!/usr/bin/env python3
"""Patch Imscribing/YangMills/YMFock.lean to fix the four `rewrite` failures:

  1. norm_sq_sector          (`← integral_ofReal` fails: RCLike.ofReal vs Complex.ofReal)
  2. sector_slope_norm_eq    (`Pi.smul_apply` can't see through `⇑(c • f)` for Lp;
                              also the `harg` identity had misplaced parentheses)
  3. ymWeightOp.map_add'     (needs `hilb_add_apply` on the RHS before `h5`)
  4. ymWeightOp.map_smul'    (needs `hilb_smul_apply` on the RHS before `h3`)

Usage:
    python3 patch_ymfock.py                       # patches Imscribing/YangMills/YMFock.lean
    python3 patch_ymfock.py path/to/YMFock.lean
    python3 patch_ymfock.py --dry-run             # show a diff, write nothing

Behaviour:
  * All-or-nothing: if any anchor is missing/ambiguous, nothing is written.
  * Idempotent: patches that are already applied are skipped.
  * Writes a `.bak` copy next to the file (disable with --no-backup).
  * Preserves LF / CRLF line endings.
"""

from __future__ import annotations

import argparse
import difflib
import shutil
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

DEFAULT_PATH = "Imscribing/YangMills/YMFock.lean"


@dataclass
class Patch:
    name: str
    new: str
    # Mode A: replace an exact string (must occur exactly once).
    old: Optional[str] = None
    # Mode B: replace the span from `start` through the first `end` after it.
    start: Optional[str] = None
    end: Optional[str] = None
    max_lines: int = 40  # sanity bound for span mode


PATCHES = [
    # ------------------------------------------------------------------ 1
    Patch(
        name="norm_sq_sector: replace `← integral_ofReal` rewrite with a calc",
        start="  rw [Complex.ofReal_pow, ← h2, h1, ← integral_ofReal]\n",
        end="(Filter.Eventually.of_forall fun p => (Complex.ofReal_pow _ _).symm)\n",
        new="""\
  rw [Complex.ofReal_pow, ← h2, h1]
  calc ∫ p, ((‖(ψ : (Fin n → Mom3) → ℂ) p‖ : ℝ) : ℂ) ^ 2 ∂(sectorMeasure n)
      = ∫ p, (((‖(ψ : (Fin n → Mom3) → ℂ) p‖ ^ 2 : ℝ)) : ℂ) ∂(sectorMeasure n) :=
        MeasureTheory.integral_congr_ae
          (Filter.Eventually.of_forall fun p => (Complex.ofReal_pow _ _).symm)
    _ = ((∫ p, ‖(ψ : (Fin n → Mom3) → ℂ) p‖ ^ 2 ∂(sectorMeasure n) : ℝ) : ℂ) := by
        first
          | exact integral_ofReal
          | exact integral_ofReal (𝕜 := ℂ)
          | exact integral_complex_ofReal
          | norm_cast
""",
    ),
    # ------------------------------------------------------------------ 2
    Patch(
        name="sector_slope_norm_eq: use hsm1/hsm2 and fix the harg identity",
        start="    rw [hadd, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hp2]\n",
        end="    exact congrArg (fun z => ‖z‖ ^ 2) harg\n",
        new="""\
    rw [hadd, Pi.add_apply, hsm1, hsm2]
    simp only [Pi.smul_apply, hp2, Pi.sub_apply, smul_eq_mul]
    rw [hp, hPh p, id_eq, hmem]
    have harg : ((s : ℂ)⁻¹) * (Complex.exp (Complex.I * ((-(s * g p : ℝ) : ℂ))) *
          ((ψ : (Fin n → Mom3) → ℂ) p) - ((ψ : (Fin n → Mom3) → ℂ) p))
        + (Complex.I : ℂ) * (((g p : ℂ)) * ((ψ : (Fin n → Mom3) → ℂ) p))
      = (((Complex.exp (Complex.I * ((-(s * g p : ℝ) : ℂ))) - 1) / (s : ℂ)
        + (Complex.I : ℂ) * ((g p : ℂ))) * ((ψ : (Fin n → Mom3) → ℂ) p)) := by
      ring
    exact congrArg (fun z => ‖z‖ ^ 2) harg
""",
    ),
    # ------------------------------------------------------------------ 3
    Patch(
        name="ymWeightOp.map_add': rewrite (f + g) n via hilb_add_apply before h5",
        old="    rw [h1, hco, hilb_add_apply (u : YMHilb) (v : YMHilb) n, h4, h5, Pi.add_apply, h2, h3]\n",
        new="""\
    rw [h1, hco, hilb_add_apply (u : YMHilb) (v : YMHilb) n, h4,
      hilb_add_apply (ymWeightVec w u) (ymWeightVec w v) n, h5]
    simp only [Pi.add_apply]
    rw [h2, h3]
""",
    ),
    # ------------------------------------------------------------------ 4
    Patch(
        name="ymWeightOp.map_smul': rewrite (c • f) n via hilb_smul_apply before h3",
        old=(
            "    rw [h1, hcs, hilb_smul_apply c (u : YMHilb) n, h4, h3, Pi.smul_apply, h2]\n"
            "    simp only [smul_eq_mul]\n"
        ),
        new="""\
    rw [h1, hcs, hilb_smul_apply c (u : YMHilb) n, h4,
      hilb_smul_apply c (ymWeightVec w u) n, h3]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2]
""",
    ),
]


def locate(text: str, p: Patch, nl: str):
    """Return (status, payload). status in {'ok', 'applied', 'fail'}."""

    def conv(s: str) -> str:
        return s.replace("\n", nl)

    new = conv(p.new)
    if new in text:
        return "applied", None

    if p.old is not None:
        old = conv(p.old)
        n = text.count(old)
        if n != 1:
            return "fail", f"anchor found {n} times (expected exactly 1)"
        i = text.index(old)
        return "ok", (i, i + len(old), new)

    start, end = conv(p.start), conv(p.end)
    n = text.count(start)
    if n != 1:
        return "fail", f"start anchor found {n} times (expected exactly 1)"
    i = text.index(start)
    j = text.find(end, i + len(start))
    if j < 0:
        return "fail", "end anchor not found after start anchor"
    j += len(end)
    if text.count(nl, i, j) > p.max_lines:
        return "fail", f"span longer than {p.max_lines} lines; refusing to replace"
    return "ok", (i, j, new)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("path", nargs="?", default=DEFAULT_PATH, help=f"Lean file (default: {DEFAULT_PATH})")
    ap.add_argument("-n", "--dry-run", action="store_true", help="print a diff, write nothing")
    ap.add_argument("--no-backup", action="store_true", help="do not write a .bak copy")
    args = ap.parse_args()

    path = Path(args.path)
    if not path.is_file():
        print(f"error: {path} not found", file=sys.stderr)
        return 2

    text = path.read_bytes().decode("utf-8")
    nl = "\r\n" if "\r\n" in text else "\n"

    edits = []
    failed = False
    for k, p in enumerate(PATCHES, 1):
        status, payload = locate(text, p, nl)
        if status == "ok":
            print(f"[{k}] apply   {p.name}")
            edits.append(payload)
        elif status == "applied":
            print(f"[{k}] skip    {p.name}  (already applied)")
        else:
            print(f"[{k}] FAIL    {p.name}: {payload}", file=sys.stderr)
            failed = True

    if failed:
        print("\nNo changes written (at least one patch could not be located).", file=sys.stderr)
        return 1

    # Reject overlapping edits, then apply back-to-front so offsets stay valid.
    edits.sort()
    for (a0, a1, _), (b0, _, _) in zip(edits, edits[1:]):
        if a1 > b0:
            print("error: overlapping patch regions", file=sys.stderr)
            return 1
    patched = text
    for i, j, new in reversed(edits):
        patched = patched[:i] + new + patched[j:]

    if patched == text:
        print("\nNothing to do.")
        return 0

    if args.dry_run:
        diff = difflib.unified_diff(
            text.splitlines(keepends=True),
            patched.splitlines(keepends=True),
            fromfile=str(path),
            tofile=f"{path} (patched)",
        )
        sys.stdout.writelines(diff)
        return 0

    if not args.no_backup:
        bak = path.with_suffix(path.suffix + ".bak")
        shutil.copy2(path, bak)
        print(f"\nbackup: {bak}")
    path.write_bytes(patched.encode("utf-8"))
    print(f"patched: {path}")
    print("Next: lake build Imscribing.YangMills.YMFock")
    return 0


if __name__ == "__main__":
    sys.exit(main())