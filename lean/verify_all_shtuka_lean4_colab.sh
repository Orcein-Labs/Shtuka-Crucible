#!/usr/bin/env bash
set -euo pipefail

# ==============================================================================
# Shtuka-Crucible Unified 1-Click Public-OSS Lean v4.34.1 Kernel Verifier
#
# Compiles and `#print axioms`-verifies BOTH standalone MIT Lean 4 obstruction
# theorems in ONE disposable sandbox run (1 elan install, 1 Mathlib cache pull):
#   1. ShtukaCP121Obstruction.lean (CP-121 all-K, all-dim Frobenius gap: 32/148803)
#   2. ShtukaW17Obstruction.lean   (W_17 K^3 -> K^4 all-field gap: 2/203 * h^2)
#
# HARD BARE-HOST GUARD:
#   Exits with code 3 unless invoked inside Google Colab (/content + Colab env),
#   or explicitly passed `--i-am-in-disposable-sandbox`, or SHTUKA_SANDBOX_OK=1.
#
# Strictly public OSS only: zero credentials, zero API keys, zero proprietary code.
# ==============================================================================

LEAN_TOOLCHAIN="leanprover/lean4:v4.34.1"
MATHLIB_REV="d13f23b723b8a846827a245b89c10fc7d3f11612"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CP121_SRC="${CP121_SRC:-$SCRIPT_DIR/ShtukaCP121Obstruction.lean}"
W17_SRC="${W17_SRC:-$SCRIPT_DIR/ShtukaW17Obstruction.lean}"
MATHLIB_PROJ_DIR="${MATHLIB_PROJ_DIR:-}"
RECEIPT_OUT="${RECEIPT_OUT:-$PWD/SHTUKA_LEAN4_KERNEL_RECEIPT.txt}"
SANDBOX_FLAG=0

usage() {
  cat <<'EOF'
Usage: verify_all_shtuka_lean4_colab.sh [OPTIONS]

Options:
  --i-am-in-disposable-sandbox  Acknowledge isolated disposable VM / container / gate-box
  --cp121 PATH                  Path to ShtukaCP121Obstruction.lean
  --w17 PATH                    Path to ShtukaW17Obstruction.lean
  --mathlib-proj DIR            Optional pre-built Mathlib Lean v4.34.1 project dir
  --receipt PATH                Output receipt file (default: ./SHTUKA_LEAN4_KERNEL_RECEIPT.txt)
  -h, --help                    Show this help message
EOF
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --i-am-in-disposable-sandbox)
      SANDBOX_FLAG=1
      shift
      ;;
    --cp121)
      CP121_SRC="${2:?Missing path for --cp121}"
      shift 2
      ;;
    --w17)
      W17_SRC="${2:?Missing path for --w17}"
      shift 2
      ;;
    --mathlib-proj)
      MATHLIB_PROJ_DIR="${2:?Missing dir for --mathlib-proj}"
      shift 2
      ;;
    --receipt)
      RECEIPT_OUT="${2:?Missing path for --receipt}"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown argument: $1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

IN_COLAB=0
if [[ -d /content && ( -n "${COLAB_RELEASE_TAG:-}" || -n "${COLAB_BACKEND_VERSION:-}" || -n "${COLAB_GPU:-}" ) ]]; then
  IN_COLAB=1
fi

if [[ "$SANDBOX_FLAG" != "1" && "$IN_COLAB" != "1" && "${SHTUKA_SANDBOX_OK:-0}" != "1" ]]; then
  echo "ERROR: Refusing bare-host lean/lake execution. Run inside Google Colab or pass --i-am-in-disposable-sandbox (or SHTUKA_SANDBOX_OK=1) inside an isolated sandbox." >&2
  exit 3
fi

for f in "$CP121_SRC" "$W17_SRC"; do
  if [[ ! -f "$f" ]]; then
    echo "ERROR: Required Lean source file not found: $f" >&2
    exit 1
  fi
done

# 1. Static Forbidden-Construct Audit (comment-stripped so docstrings don't trigger)
strip_lean_comments() {
  awk '
    BEGIN { in_block = 0 }
    {
      line = $0
      out = ""
      i = 1
      n = length(line)
      while (i <= n) {
        c2 = substr(line, i, 2)
        if (in_block > 0) {
          if (c2 == "/-") { in_block++; i += 2; continue }
          if (c2 == "-/") { in_block--; i += 2; continue }
          i++
        } else {
          if (c2 == "/-") { in_block++; i += 2; continue }
          if (c2 == "--") { break }
          out = out substr(line, i, 1)
          i++
        }
      }
      print out
    }
  ' "$1"
}

FORBIDDEN_RE='\b(sorry|admit|axiom|native_decide|unsafe|partial|sorryAx|ofReduceBool|trustCompiler|skipKernelTC)\b|@\[extern|@\[implemented_by'

for src in "$CP121_SRC" "$W17_SRC"; do
  base="$(basename "$src")"
  stripped="$(strip_lean_comments "$src")"
  if printf '%s\n' "$stripped" | grep -Eq "$FORBIDDEN_RE"; then
    echo "FAIL: Forbidden token/attribute found in code tokens of $base." >&2
    exit 2
  fi
  if ! grep -Eq '^import Mathlib([[:space:]]|$)' "$src"; then
    echo "FAIL: $base must import Mathlib." >&2
    exit 2
  fi
  echo "[PASS] Static 12-token audit clean: $base"
done

CP121_SHA="$(sha256sum "$CP121_SRC" | awk '{print $1}')"
W17_SHA="$(sha256sum "$W17_SRC" | awk '{print $1}')"
CP121_LINES="$(wc -l < "$CP121_SRC" | tr -d '[:space:]')"
W17_LINES="$(wc -l < "$W17_SRC" | tr -d '[:space:]')"

echo "[INFO] ShtukaCP121Obstruction.lean : $CP121_LINES lines | sha256=$CP121_SHA"
echo "[INFO] ShtukaW17Obstruction.lean   : $W17_LINES lines | sha256=$W17_SHA"

# 2. Disposable Sandbox Workspace & Cleanup Trap
SANDBOX_DIR="$(mktemp -d "${TMPDIR:-/tmp}/shtuka_all_lean4_sandbox.XXXXXX")"
cleanup() {
  rm -rf "$SANDBOX_DIR"
}
trap cleanup EXIT

# Ensure pinned Lean v4.34.1 toolchain is installed (single elan bootstrap if absent)
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lake >/dev/null 2>&1; then
  echo "[INFO] Installing elan + $LEAN_TOOLCHAIN inside disposable sandbox..."
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain "$LEAN_TOOLCHAIN"
  export PATH="$HOME/.elan/bin:$PATH"
fi

PROJ_SANDBOX="$SANDBOX_DIR/shtuka_lean4_proj"
if [[ -n "$MATHLIB_PROJ_DIR" && -d "$MATHLIB_PROJ_DIR" ]]; then
  cp -a "$MATHLIB_PROJ_DIR" "$PROJ_SANDBOX"
else
  mkdir -p "$PROJ_SANDBOX"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$PROJ_SANDBOX/lean-toolchain"
  cat > "$PROJ_SANDBOX/lakefile.toml" <<EOF
name = "shtuka_obstructions"
defaultTargets = ["ShtukaCP121Obstruction", "ShtukaW17Obstruction"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "$MATHLIB_REV"

[[lean_lib]]
name = "ShtukaCP121Obstruction"
globs = ["ShtukaCP121Obstruction"]
leanOptions = { autoImplicit = false, relaxedAutoImplicit = false, maxSynthPendingDepth = 3 }

[[lean_lib]]
name = "ShtukaW17Obstruction"
globs = ["ShtukaW17Obstruction"]
leanOptions = { autoImplicit = false, relaxedAutoImplicit = false, maxSynthPendingDepth = 3 }
EOF
fi

cp "$CP121_SRC" "$PROJ_SANDBOX/ShtukaCP121Obstruction.lean"
cp "$W17_SRC" "$PROJ_SANDBOX/ShtukaW17Obstruction.lean"

if [[ -f "$PROJ_SANDBOX/lakefile.toml" ]]; then
  for mod in ShtukaCP121Obstruction ShtukaW17Obstruction; do
    if ! grep -q "$mod" "$PROJ_SANDBOX/lakefile.toml"; then
      printf '\n[[lean_lib]]\nname = "%s"\n' "$mod" >> "$PROJ_SANDBOX/lakefile.toml"
    fi
  done
fi

cat > "$PROJ_SANDBOX/CheckAllShtukaAxioms.lean" <<'EOF'
import ShtukaCP121Obstruction
import ShtukaW17Obstruction

-- ShtukaCP121Obstruction (29 public theorems)
#print axioms ShtukaCP121.wl_udut_ok
#print axioms ShtukaCP121.wl_frob_norm_ok
#print axioms ShtukaCP121.wl_m6_pair_ok
#print axioms ShtukaCP121.perms8_valid_ok
#print axioms ShtukaCP121.orbit_reps_sym_ok
#print axioms ShtukaCP121.spn_certs_ok_0
#print axioms ShtukaCP121.spn_certs_ok_1
#print axioms ShtukaCP121.spn_certs_ok_2
#print axioms ShtukaCP121.spn_certs_ok_3
#print axioms ShtukaCP121.spn_certs_ok_4
#print axioms ShtukaCP121.spn_certs_ok
#print axioms ShtukaCP121.kkt_orbit_ok_0
#print axioms ShtukaCP121.kkt_orbit_ok_1
#print axioms ShtukaCP121.kkt_orbit_ok_2
#print axioms ShtukaCP121.kkt_orbit_ok_3
#print axioms ShtukaCP121.kkt_orbit_ok_4
#print axioms ShtukaCP121.kkt_orbit_ok_5
#print axioms ShtukaCP121.kkt_certs_ok
#print axioms ShtukaCP121.all_orbits_covered
#print axioms ShtukaCP121.orbit_reps_len_ok
#print axioms ShtukaCP121.all_rgs_covered
#print axioms ShtukaCP121.inMask_bool_bit_ok
#print axioms ShtukaCP121.two_color_sign_flip_relabels
#print axioms ShtukaCP121.rank_metric_negative_amplitude_impossible
#print axioms ShtukaCP121.wl_gram_nonneg
#print axioms ShtukaCP121.bell6_copositive
#print axioms ShtukaCP121.cp121_uniform_frobenius_gap
#print axioms ShtukaCP121.cp121_uniform_frobenius_gap_raw
#print axioms ShtukaCP121.cp121_hypotheses_nonvacuous

-- ShtukaW17Obstruction (9 public theorems)
#print axioms ShtukaW17.w17_explicit_match
#print axioms ShtukaW17.w17_frob_norm_ok
#print axioms ShtukaW17.w17_m17_inner_ok
#print axioms ShtukaW17.m17_sym_ok
#print axioms ShtukaW17.w17_gram_nonneg
#print axioms ShtukaW17.subspace17_w17_nonneg
#print axioms ShtukaW17.w17_uniform_frobenius_gap
#print axioms ShtukaW17.subspace_packets_frobenius_gap
#print axioms ShtukaW17.w17_hypotheses_nonvacuous
EOF

# 3. Single Unified Build + 38-Theorem Axiom Check
START_UTC="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
T0="$(date +%s)"

pushd "$PROJ_SANDBOX" >/dev/null

LEAN_VER="$(lean --version)"
echo "[INFO] $LEAN_VER"
if [[ "$LEAN_VER" != *"4.34.1"* ]]; then
  echo "FAIL: Expected Lean 4.34.1, got: $LEAN_VER" >&2
  exit 2
fi

if [[ -z "$MATHLIB_PROJ_DIR" ]]; then
  echo "[INFO] Downloading precompiled Mathlib ($MATHLIB_REV) .olean cache..."
  lake exe cache get
fi

echo "[INFO] Building ShtukaCP121Obstruction and ShtukaW17Obstruction..."
rc=0
BUILD_OUT="$(lake build ShtukaCP121Obstruction ShtukaW17Obstruction 2>&1)" || rc=$?
echo "$BUILD_OUT"
(( rc == 0 )) || exit "$rc"

echo "[INFO] Checking #print axioms across all 38 public theorems..."
rc=0
AXIOM_OUT="$(lake env lean "$PROJ_SANDBOX/CheckAllShtukaAxioms.lean" 2>&1)" || rc=$?
echo "$AXIOM_OUT"
(( rc == 0 )) || exit "$rc"

if echo "$AXIOM_OUT" | grep -q "sorryAx"; then
  echo "FAIL: sorryAx detected in Lean kernel output!" >&2
  exit 2
fi

BAD_AXIOMS="$(echo "$AXIOM_OUT" | grep -E "depends on axioms:" | grep -Ev '^.+depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$' || true)"
if [[ -n "$BAD_AXIOMS" ]]; then
  echo "FAIL: Non-standard axioms detected:" >&2
  echo "$BAD_AXIOMS" >&2
  exit 2
fi

CNT_OK="$(echo "$AXIOM_OUT" | grep -Ec "depends on axioms:|does not depend on any axioms" || true)"
if [[ "$CNT_OK" -lt 38 ]]; then
  echo "FAIL: Expected 38 axiom reports (29 CP121 + 9 W17), got $CNT_OK" >&2
  exit 2
fi

popd >/dev/null

T1="$(date +%s)"
END_UTC="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
ELAPSED_S="$((T1 - T0))"

# 4. Emit Clean Copy-Pasteable Receipt for Orcein-Labs/Shtuka-Crucible v0.1.1
mkdir -p "$(dirname "$RECEIPT_OUT")"
cat > "$RECEIPT_OUT" <<EOF
==============================================================================
SHTUKA-CRUCIBLE LEAN 4 KERNEL VERIFICATION RECEIPT
==============================================================================
Start UTC     : $START_UTC
End UTC       : $END_UTC
Elapsed (s)   : ${ELAPSED_S}s
Toolchain     : $LEAN_TOOLCHAIN
Lean Version  : $LEAN_VER
Mathlib Rev   : $MATHLIB_REV
Static Audit  : PASS (0 forbidden tokens across 12-token scan on both files)
Build Target  : lake build ShtukaCP121Obstruction ShtukaW17Obstruction (exit 0)
Axiom Gate    : PASS ($CNT_OK/38 public theorems strictly subset of {propext, Classical.choice, Quot.sound})

Input SHA-256 Fingerprints:
  ShtukaCP121Obstruction.lean ($CP121_LINES lines): $CP121_SHA
  ShtukaW17Obstruction.lean   ($W17_LINES lines): $W17_SHA

Exact #print axioms Output:
$AXIOM_OUT
==============================================================================
VERDICT: PASS
==============================================================================
EOF

echo "[PASS] Unified Lean v4.34.1 kernel verification PASSED ($CNT_OK/38 theorems, ${ELAPSED_S}s)."
echo "[PASS] Receipt written to: $RECEIPT_OUT"
