# Statement Trust Sheet (`Shtuka-Crucible v0.1.2`)

**Audience:** Mathematician / referee 5-minute trust audit (plain math side-by-side with exact Lean 4 signatures, complete transitive definition chains down to Mathlib, non-vacuity check, and license/scope boundaries).  
**Order of Presentation:** Deterministic obstruction theorems backing `CP-121` (`W_L`, `W_17`) first; `EffectiveRothVariant` (`v285448` / `project-11`) provided separately as opt-in.

---

## 1. Plain Math Beside Exact Lean 4 Statements

### A. Strike 1 — All-`K`, All-Dimension `CP-121` 6-Flag Obstruction (`W_L`)
- **Lean file:** `lean/ShtukaCP121Obstruction.lean` (`L1970–1973`, **`[KERNEL-VERIFIED — Lean v4.34.1, {propext, Classical.choice, Quot.sound} only]`**, receipt `lean/SHTUKA_LEAN4_KERNEL_RECEIPT.txt`)
- **Mathematical statement:** For any `M`-dimensional scalar Hilbert vectors $v_0, \dots, v_5 \in \mathbb{R}^M$ and any $K$ rank-1 `CP-120-S` shift packets with colorings $c_k : \{0..5\} \to \mathbb{N}$ and nonnegative amplitudes $w_{k,i} \ge 0$, let $M_{\text{cand}}(i, j) = \langle v_i, v_j \rangle + \sum_{k=0}^{K-1} (-1)^{\mathbf{1}[c_k(i) \ne c_k(j)]} w_{k,i} w_{k,j}$. Then $M_{\text{cand}}$ is uniformly separated in Frobenius norm from Brox's 6-flag target $M_6$:
  $$\sum_{i,j=0}^{5} \bigl(M_{\text{cand}}(i, j) - M_6(i, j)\bigr)^2 \ge \frac{32}{148803} \quad \Bigl(\implies \|M_{\text{cand}} - M_6\|_F \ge \sqrt{\tfrac{32}{148803}} \approx 0.0146645636\Bigr).$$
- **Exact Lean text:**
```lean
theorem cp121_uniform_frobenius_gap {K M : ℕ} (v : Fin 6 → (Fin M → ℝ))
    (pkt : CP120Packet K) (h_mono : MonotoneChainPacket pkt) :
    (32 : ℝ) / 148803 ≤
      ∑ i : Fin 6, ∑ j : Fin 6, (candidateCov v pkt i j - m6Matrix i j) ^ 2
```
  *(Unbundled raw corollary `cp121_uniform_frobenius_gap_raw` at `L2054–2061` takes `c : Fin K → Fin 6 → ℕ`, `w : Fin K → Fin 6 → ℝ`, `hw : ∀ k i, 0 ≤ w k i` directly with no `CP120Packet` struct.)*

### B. Boss 4 — All-`K`, All-Field `K^3 -> K^4` Dimension-Jump Obstruction (`W_17`)
- **Lean file:** `lean/ShtukaW17Obstruction.lean` (`L982–993`, **`[KERNEL-VERIFIED — Lean v4.34.1, {propext, Classical.choice, Quot.sound} only]`**, receipt `lean/SHTUKA_LEAN4_KERNEL_RECEIPT.txt`)
- **Mathematical statement:** For any division ring / field $F$, any $F$-vector space $V$, any $M \in \mathbb{N}$, scalar vectors $v_0, \dots, v_{16} \in \mathbb{R}^M$, any $K$ containment-respecting 17-flag subspace packets $U^{(k)}$ (`U(b_a), U(b_b), U(b_{ab}) <= U(D_{ab}) <= U(D)`) with $\dim_F U^{(k)}(D) \le 3$, nonnegative packet weights $w_k \ge 0$, and scale $h \ge 0$:
  $$\sum_{i,j=0}^{16} \Bigl(\langle v_i, v_j \rangle + \sum_{k=0}^{K-1} w_k \dim_F\bigl(U^{(k)}_i \cap U^{(k)}_j\bigr) - h \cdot M_{17}(i, j)\Bigr)^2 \ge \frac{2}{203} h^2 \quad \Bigl(\implies \|M_{\text{cand}} - h M_{17}\|_F \ge \frac{2}{\sqrt{406}} h \approx 0.0992583333 h\Bigr).$$
- **Exact Lean text:**
```lean
theorem subspace_packets_frobenius_gap {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {K M : ℕ} (v : Fin 17 → (Fin M → ℝ))
    (pkt : Fin K → Subspace17Packet F V)
    [∀ k : Fin K, FiniteDimensional F ↥((pkt k).U totalD)]
    (h_dim3 : ∀ k : Fin K, Module.finrank F ↥((pkt k).U totalD) ≤ 3)
    (w : Fin K → ℝ) (hw : ∀ k : Fin K, 0 ≤ w k)
    {h : ℝ} (hh : 0 ≤ h) :
    (2 : ℝ) / 203 * h ^ 2 ≤
      ∑ i : Fin 17, ∑ j : Fin 17,
        ((∑ m : Fin M, v i m * v j m) +
          (∑ k : Fin K, w k * subspaceGram (pkt k).U i j) - h * m17Entry i j) ^ 2
```
  *(Multi-field adapter `w17_uniform_frobenius_gap` at `L903–907` allows mixing subspace packets from different fields via the proved universe-0 packaging `Subspace17Packet.toConfig` at `L883–887`.)*

### C. Strike 2 (Opt-In) — Strictly Sharpened `EffectiveRothVariant` (`2^59` + 3-Log Reduction)
- **Lean file:** `lean/upstream_alpoge_variant/EffectiveRothVariant.lean` (`L618–643`, **`KERNEL-VERIFIED PASS 7/7`** on Lean `v4.34.1`, Mathlib `d13f23b7`; imports only `Mathlib`, `P.M57823`, `P.M51623` — zero wrapper imports)
- **Mathematical statement:** For every $n \in \mathbb{N}$, irreducible $f \in \mathbb{Z}[X]$ of degree $e = \deg f \ge 2$, real root $\alpha$ of $f$, and $x, y \in \mathbb{Z}$ with $y > 0$ and $\log y \ge \mathrm{rothSharpThreshold}(e, n) \cdot (1 + \log(\|f\|_1))$, we have $|\alpha - x/y| > y^{-2 - 1/(n+1)}$, where $\mathrm{rothSharpThreshold}(e, n) < \mathrm{rothExplicitThreshold}(e, n)$ unconditionally for all $(e, n)$ (`32x` constant improvement plus 3 fewer powers of $\log(n+1)$ in the tower exponent).
- **Exact Lean text:**
```lean
theorem statement : Statement
theorem strictly_sharper_than_alpoge (e n : ℕ) :
    rothSharpThreshold e n < rothExplicitThresholdRef e n
```
  where `Statement := rpow_lt_abs_sub_of_rothSharpThreshold` (`L47–57`) and `rothExplicitThresholdRef` (`L43–44`) is definitionally equal (`rfl`) to upstream `EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold`.

---

## 2. Transitive Definitions Chain Down to Mathlib

Every custom symbol appearing in the statements above unfolds directly to standard `Mathlib` / Lean 4 primitives with zero hidden axioms or wrappers:

| Symbol & Exact Location | Exact Unfolded Definition | Mathlib / Core Grounding |
|---|---|---|
| `CP120Packet K` (`CP121:995–997`) | `{ color : Fin K → Fin 6 → ℕ, amp : Fin K → Fin 6 → ℝ }` | Unconstrained record (`Fin`, `ℕ`, `ℝ`) |
| `MonotoneChainPacket pkt` (`CP121:1004–1005`) | `∀ k : Fin K, ∀ i : Fin 6, 0 ≤ pkt.amp k i` | Explicit `CP-120-S` / `CP-121-X §2` model hypothesis (per-packet sign-flip identity proved for `r=2` in `two_color_sign_flip_relabels`, `L1016`; carried as a model hypothesis for `r ≥ 3`) |
| `packetCov c w i j` (`CP121:1008–1009`) | `(if c i = c j then (1 : ℝ) else -1) * w i * w j` | Standard `ℝ` arithmetic & decidable `ℕ` equality |
| `candidateCov v pkt i j` (`CP121:1967–1968`) | `(∑ m : Fin M, v i m * v j m) + ∑ k : Fin K, packetCov (pkt.color k) (pkt.amp k) i j` | `Finset.sum` (`Fintype (Fin M)`, `Fintype (Fin K)`) |
| `m6Matrix i j` (`CP121:1964–1965`) via `m6IntEntry` (`L831+`) | `[b2, b12, D12, b3, b13, D13]` submatrix: diag `[1,1,2,1,1,2]`, `(0,2)=(1,2)=(2,5)=(3,5)=(4,5)=1` (symmetric), else `0` | Explicit `Int → ℝ` cast (`m6IntEntry`) |
| `pairA, pairB, pairBit, pairD, totalD` (`W17:44–77`) | `6` pairs `(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)`, parity bits `4..9`, pair subspaces `10..15`, total `D = 16` | `Fin 6 → Fin 17` / `Fin 17` literals |
| `Subspace17Packet K V` (`W17:568–572`) | `{ U : Fin 17 → Submodule K V, pair_sub : ∀ p, U (pairA p) ≤ U (pairD p) ∧ U (pairB p) ≤ U (pairD p) ∧ U (pairBit p) ≤ U (pairD p), d_sub : ∀ p, U (pairD p) ≤ U totalD }` | `Mathlib.LinearAlgebra` (`Submodule K V`, `≤`) |
| `subspaceGram U i j` (`W17:574–576`) | `(Module.finrank K ↥(U i ⊓ U j) : ℝ)` | `Module.finrank`, `Submodule.inf` (`⊓`) |
| `m17Entry i j` (`W17:231`) via `m17Int` (`L128+`) | Exact symmetric `17×17` `M_17` table (`diag 1..1,2..2,4`; `inPairNat` / factor / splitting intersections) | Explicit `Int → ℝ` cast (`m17Int`) |
| `rothSharpThreshold e n` (`Roth:38–39`) | `2 ^ (2 ^ 59 * (n + 1) ^ 6 * (Nat.log 2 e + 1) ^ 3 * (Nat.log 2 (e * (n + 1)) + 2) ^ 2)` | `Nat.pow`, `Nat.log` |
| `rothExplicitThresholdRef e n` (`Roth:43–44`) | `2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)` (`rfl`-equal to `EffectiveRoth` reference) | `Nat.pow`, `Nat.log` |

---

## 3. Non-Vacuity Check (`[KERNEL-VERIFIED — Lean v4.34.1, {propext, Classical.choice, Quot.sound} only]`)

- **Live kernel-checked non-vacuity status:** Both obstruction files now contain live, kernel-checked non-vacuity witness theorems verified in `lean/SHTUKA_LEAN4_KERNEL_RECEIPT.txt` (`a0521ad6d464c25f`, `38/38` source theorems PASS out of `32` + `18` total public theorems including structure-generated projections, `{propext, Classical.choice, Quot.sound}` only):
  - `ShtukaCP121.cp121_hypotheses_nonvacuous` (`lean/ShtukaCP121Obstruction.lean:2065–2070`, SHA-256 prefix `9d51699d2ce237d5`)
  - `ShtukaW17.w17_hypotheses_nonvacuous` (`lean/ShtukaW17Obstruction.lean:997–1008`, SHA-256 prefix `e9b11b654bed819c`)
  - (`EffectiveRothVariant.lean` is proved unconditional/inhabited via `e = 3, n = 0` inside `cubic_corollary` and `Polynomial.X^3 - 2`.)

```lean
-- ShtukaCP121Obstruction.lean (L2065–2070):
theorem cp121_hypotheses_nonvacuous :
    ∃ (K M : ℕ) (v : Fin 6 → (Fin M → ℝ)) (pkt : CP120Packet K),
      MonotoneChainPacket pkt ∧ 1 ≤ K ∧ 1 ≤ M := by
  refine ⟨1, 1, (fun _ _ => 1), ⟨fun _ _ => 0, fun _ _ => 1⟩, ?_, le_rfl, le_rfl⟩
  intro _ _
  exact zero_le_one

-- ShtukaW17Obstruction.lean (L997–1008, full-rank ℚ^3 witness):
theorem w17_hypotheses_nonvacuous :
    ∃ (pkt : Subspace17Packet ℚ (Fin 3 → ℚ))
      (_ : FiniteDimensional ℚ ↥(pkt.U totalD)),
      Module.finrank ℚ ↥(pkt.U totalD) ≤ 3 := by
  let pkt : Subspace17Packet ℚ (Fin 3 → ℚ) :=
    { U := fun _ => ⊤
      pair_sub := fun _ => ⟨le_top, le_top, le_top⟩
      d_sub := fun _ => le_top }
  have hfin : FiniteDimensional ℚ ↥(pkt.U totalD) := inferInstance
  have hdim : Module.finrank ℚ ↥(pkt.U totalD) ≤ 3 :=
    (Submodule.finrank_le (pkt.U totalD)).trans (Module.finrank_fin_fun ℚ).le
  exact ⟨pkt, hfin, hdim⟩
```

---

## 4. Scope, Epistemic Status & Explicit MIT License

- **Deterministic stress-test obstructions (`W_L`, `W_17`) vs. opt-in `v285448` variant:** `certify_cp121_gluing_mit.jl` (`f5b412fcd6d7a649`) and `certify_w17_k3_k4_mit.jl` (`d83ff1f200b5535c`) are pure-stdlib Julia exact-rational proofs (verified green); `ShtukaCP121Obstruction.lean` (`9d51699d2ce237d5`, `29/29` source theorems / `32` total public) and `ShtukaW17Obstruction.lean` (`e9b11b654bed819c`, `9/9` source theorems / `18` total public) are **`[KERNEL-VERIFIED — Lean v4.34.1, {propext, Classical.choice, Quot.sound} only]`** (`38/38` source theorems, receipt `lean/SHTUKA_LEAN4_KERNEL_RECEIPT.txt`); `EffectiveRothVariant.lean` is an opt-in upstream `project-11` sharpening marked `KERNEL-VERIFIED PASS 7/7` on Lean `v4.34.1`.
- **No third-party Lean source mirrored:** `EffectiveRothVariant.lean` cites upstream `P.M57823` and `P.M51623` by import only.
- **License:** MIT License (`Copyright (c) 2026 Matt C (Orcein Labs)`) — see [LICENSE](LICENSE).
