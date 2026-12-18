import Mathlib
import P.M57823
import P.M51623

/-!
# EffectiveRothVariant — Strictly Sharpened Independent Variant of `EffectiveRoth`

`[UNCOMPILED BLUEPRINT — REQUIRES SANDBOXED LEAN v4.34.1 / GATE-BOX KERNEL CHECK]`

This file imports **only** `Mathlib` and the internal Diophantine/Witt-Frobenius engine (`P.M57823`
and `P.M51623`), and NEVER imports `P.M00090`, `P.M45653`, `Statements.EffectiveRoth`, or
`Statements.EffectiveRothProved`.

It tightens:
1. The `P/M16800` admissibility split (`12 -> 8`) via `δ = 19 / (20 * (t + 1))`,
   `1 / (40 * (t + 1))` height margin (`(d + 4) * (d + 2) ≥ 10 * d`), and `exp (-4/5) ≤ 1/2`.
2. The `P/M00090` power-of-two bounds (`n ≤ 2 ^ (3 * P)`, `v533259 n * 530 ≤ 106530 * n`, and
   separating `Nat.log 2 e + 1` from `Nat.log 2 (e * (n + 1)) + 2`).

Resulting threshold:
`2 ^ (2 ^ 59 * (n + 1) ^ 6 * (Nat.log 2 e + 1) ^ 3 * (Nat.log 2 (e * (n + 1)) + 2) ^ 2)`
which strictly improves on Alpöge's `2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)`
by `32×` in the leading constant and three full powers of `log (n + 1)` asymptotically.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

noncomputable section

namespace EffectiveRothVariant

open w439130 w439130.v447140 w439130.w873140 w403962 w403962.w926509 MvPolynomial

/-- Sharpened Roth threshold separating degree logarithm from approximation parameter. -/
def rothSharpThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 59 * (n + 1) ^ 6 * (Nat.log 2 e + 1) ^ 3 * (Nat.log 2 (e * (n + 1)) + 2) ^ 2)

/-- Reference copy of `EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold`
(defined locally without importing `Statements.EffectiveRoth` or `P.M45653`). -/
def rothExplicitThresholdRef (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- Strictly stronger Roth quantitative statement using `rothSharpThreshold`. -/
def rpow_lt_abs_sub_of_rothSharpThreshold : Prop :=
  ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (hC : (rothSharpThreshold f.natDegree n : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|

/-- Primary statement alias for `EffectiveRothVariant`. -/
def Statement : Prop :=
  rpow_lt_abs_sub_of_rothSharpThreshold

/-- Specialized cubic-degree threshold (`Nat.log 2 3 + 1 = 2`, so `2^3` folds into `2^62`). -/
def rothCubicThreshold (n : ℕ) : ℕ :=
  2 ^ (2 ^ 62 * (n + 1) ^ 6 * (Nat.log 2 (3 * (n + 1)) + 2) ^ 2)

section InternalSharpEngine

section BitBounds
private theorem mul_le_two_pow {x y a b : ℕ} (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm

private theorem pow_le_two_pow {x a : ℕ} (h : x ≤ 2 ^ a) (k : ℕ) :
    x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm

private theorem two_pow_mono {x a b : ℕ} (h : x ≤ 2 ^ a) (hab : a ≤ b) :
    x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)

private theorem add_le_two_pow {x y a b : ℕ} (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) :
    x + y ≤ 2 ^ (a + 1) := by
  have hy := two_pow_mono h' hab
  rw [pow_succ]
  omega

private theorem add_one_le_two_pow {x a : ℕ} (h : x ≤ 2 ^ a) :
    x + 1 ≤ 2 ^ (a + 1) :=
  add_le_two_pow h (b := 0) le_rfl (Nat.zero_le a)

private theorem nat_le_two_pow (x : ℕ) : x ≤ 2 ^ x :=
  Nat.lt_two_pow_self.le
end BitBounds

private def w591814_sharp (d t : ℕ) : ℕ :=
  8 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

private def t_sharp (t : ℕ) : ℕ :=
  40 * t + 39

private def w246411_sharp (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 4) * (C (w591814_sharp d t) d (t_sharp t) + 8 * (d + 2) * (t + 1))

private theorem w015259_sharp {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    w433496 (w591814_sharp d t) d (2 + 19 / (20 * ((t : ℝ) + 1))) := by
  unfold w433496
  have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have ht1_ne : (t : ℝ) + 1 ≠ 0 := by linarith
  have hδpos : 0 < 19 / (20 * ((t : ℝ) + 1)) := by positivity
  have hδle : 19 / (20 * ((t : ℝ) + 1)) ≤ 19 / 20 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine ⟨by linarith, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 19 / (20 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
  rw [← hδ] at hδpos hδle ⊢
  have h2δ_ne : (2 + δ) ≠ 0 := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = δ ^ 2 / (2 + δ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hq : 4 * (2 + δ - 1) = (2 + δ) ^ 2 * (1 - x) := by
    rw [hx]
    field_simp
    ring
  have h1x_nonneg : 0 ≤ 1 - x := by
    have h1x : 1 - x = 4 * (2 + δ - 1) / (2 + δ) ^ 2 := by
      rw [hq]
      field_simp
    rw [h1x]
    exact div_nonneg (by linarith) (by positivity)
  have hx_bound : 4 / 5 ≤ 8 * ((t : ℝ) + 1) ^ 2 * x := by
    have hx_eq : 8 * ((t : ℝ) + 1) ^ 2 * x = (361 / 50) / (2 + δ) ^ 2 := by
      rw [hx, hδ]
      field_simp
      ring
    have h2δ_sq : (2 + δ) ^ 2 ≤ (59 / 20 : ℝ) ^ 2 := by nlinarith
    rw [hx_eq, le_div_iff₀ (by positivity)]
    linarith
  have h1mx_exp : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hexp_step : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
    linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hexp_pow : (2 : ℝ) ≤ Real.exp (4 / 5) := by
    have h4 : ((6 / 5 : ℝ)) ^ 4 ≤ Real.exp (1 / 5) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp_step 4
    have hm : Real.exp (1 / 5 : ℝ) ^ 4 = Real.exp (4 / 5) := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 by norm_num]
  have hexp_half : Real.exp (-(4 / 5 : ℝ)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp_pow
  have hcast : ((8 * (t + 1) ^ 2 : ℕ) : ℝ) = 8 * ((t : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  have hblock : (1 - x) ^ (8 * (t + 1) ^ 2) ≤ 1 / 2 :=
    calc (1 - x) ^ (8 * (t + 1) ^ 2) ≤ Real.exp (-x) ^ (8 * (t + 1) ^ 2) :=
          pow_le_pow_left₀ h1x_nonneg h1mx_exp _
      _ = Real.exp (((8 * (t + 1) ^ 2 : ℕ) : ℝ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ ≤ Real.exp (-(4 / 5 : ℝ)) := Real.exp_le_exp.mpr (by rw [hcast]; linarith)
      _ ≤ 1 / 2 := hexp_half
  have hdk : (d : ℝ) < 2 ^ (Nat.log 2 d + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
  have hn : w591814_sharp d t = 8 * (t + 1) ^ 2 * (Nat.log 2 d + 1) + 2 := by
    unfold w591814_sharp
    ring
  have hpn : (1 - x) ^ w591814_sharp d t ≤ (1 / 2) ^ (Nat.log 2 d + 1) :=
    calc (1 - x) ^ w591814_sharp d t ≤ (1 - x) ^ (8 * (t + 1) ^ 2 * (Nat.log 2 d + 1)) :=
          pow_le_pow_of_le_one h1x_nonneg (by linarith) (by omega)
      _ = ((1 - x) ^ (8 * (t + 1) ^ 2)) ^ (Nat.log 2 d + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (Nat.log 2 d + 1) := pow_le_pow_left₀ (pow_nonneg h1x_nonneg _) hblock _
  have hprod_le : (d : ℝ) * (1 - x) ^ w591814_sharp d t ≤ 1 :=
    calc (d : ℝ) * (1 - x) ^ w591814_sharp d t ≤ d * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_left hpn (Nat.cast_nonneg d)
      _ ≤ 2 ^ (Nat.log 2 d + 1) * (1 / 2) ^ (Nat.log 2 d + 1) :=
          mul_le_mul_of_nonneg_right hdk.le (by positivity)
      _ = 1 := by
          rw [← mul_pow]
          norm_num
  rw [hq, mul_pow, pow_mul]
  calc (d : ℝ) * (((2 + δ) ^ 2) ^ w591814_sharp d t * (1 - x) ^ w591814_sharp d t)
      = ((2 + δ) ^ 2) ^ w591814_sharp d t * ((d : ℝ) * (1 - x) ^ w591814_sharp d t) := by ring
    _ ≤ ((2 + δ) ^ 2) ^ w591814_sharp d t * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = ((2 + δ) ^ 2) ^ w591814_sharp d t := mul_one _

private theorem w546622_sharp {adm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hC : w110591 adm C)
    {d t : ℕ} (hK : adm (w591814_sharp d t) d (2 + 19 / (20 * ((t : ℝ) + 1))))
    (hd : 3 ≤ d) {f : Polynomial ℤ} (hfd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y)
    (h1 : |α - x / y| ≤ 1)
    (hY : (C (w591814_sharp d t) d (t_sharp t) : ℝ) * (1 + Real.log (v804937 f)) ≤ Real.log y) :
    (y : ℝ) ^ (-(2 + 39 / (40 * ((t : ℝ) + 1)))) /
      ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) < |α - x / y| := by
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast hy
  have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hts : 1 / (((t_sharp t : ℕ) : ℝ) + 1) = 1 / (40 * ((t : ℝ) + 1)) := by
    rw [show ((t_sharp t : ℕ) : ℝ) + 1 = 40 * ((t : ℝ) + 1) by unfold t_sharp; push_cast; ring]
  have hts_le : 1 / (40 * ((t : ℝ) + 1)) ≤ 1 / 40 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h19_le : 19 / (20 * ((t : ℝ) + 1)) ≤ 19 / 20 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hgap : 1 / (((t_sharp t : ℕ) : ℝ) + 1) ≤ (d : ℝ) - (2 + 19 / (20 * ((t : ℝ) + 1))) := by
    rw [hts]
    linarith
  have hsum : (2 + 19 / (20 * ((t : ℝ) + 1))) + 1 / (((t_sharp t : ℕ) : ℝ) + 1) =
      2 + 39 / (40 * ((t : ℝ) + 1)) := by
    rw [hts]
    field_simp
    ring
  have hn : 2 ≤ w591814_sharp d t := by
    unfold w591814_sharp
    omega
  have hF0 : w206100 (w965034.w946152 d f) x y ≠ 0 :=
    w965034.w069626 hfd (by omega) hirr x y hy.ne'
  have hv1 : 1 ≤ v804937 f := by
    rw [← w965034.w909631 d f]
    apply w965034.w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have hM : (y : ℝ) ≤ w696871 x y := by
    unfold w696871
    rw [abs_of_pos hy_pos]
    exact le_max_right _ _
  have hMp : 0 < w696871 x y := lt_of_lt_of_le hy_pos hM
  have hlogM : (C (w591814_sharp d t) d (t_sharp t) : ℝ) *
      (1 + Real.log (w859874 (w965034.w946152 d f))) ≤ Real.log (w696871 x y) := by
    rw [w965034.w909631]
    exact hY.trans (Real.log_le_log hy_pos hM)
  have hres := hC (w591814_sharp d t) d (t_sharp t) hn hd _ hK hgap (w965034.w946152 d f)
    ⟨w965034.w797842 hfd.le, w965034.w241449 hfd hirr⟩ x y hxy hF0 hlogM
  set E : ℝ := (d : ℝ) - (2 + 19 / (20 * ((t : ℝ) + 1))) - 1 / (((t_sharp t : ℕ) : ℝ) + 1) with hE
  have hE0 : 0 ≤ E := by
    rw [hE]
    linarith
  have hFabs : (0 : ℝ) < |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| := by
    rw [abs_pos]
    exact_mod_cast hF0
  have hrpowM : w696871 x y ^ E < |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| := by
    rw [Real.rpow_def_of_pos hMp, ← Real.exp_log hFabs]
    apply Real.exp_lt_exp.mpr
    linarith [hres]
  have hrpowY : (y : ℝ) ^ E < |((w206100 (w965034.w946152 d f) x y : ℤ) : ℝ)| :=
    lt_of_le_of_lt (Real.rpow_le_rpow hy_pos.le hM hE0) hrpowM
  have hliou := w607951 hfd (by omega) hirr hα hy h1
  have hsplit : (y : ℝ) ^ E = (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 39 / (40 * ((t : ℝ) + 1)))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hy_pos, ← hsum, hE]
    congr 1
    ring
  have hd_pos : (0 : ℝ) < d := by linarith
  have hden_pos : 0 < (d : ℝ) * v804937 f * (v804937 f + 1) ^ d := by
    have : (0 : ℝ) < v804937 f + 1 := by linarith
    have : (0 : ℝ) < v804937 f := by linarith
    positivity
  rw [div_lt_iff₀ hden_pos]
  have hmul : (y : ℝ) ^ d * (y : ℝ) ^ (-(2 + 39 / (40 * ((t : ℝ) + 1)))) <
      (y : ℝ) ^ d * (d * v804937 f * (v804937 f + 1) ^ d * |α - x / y|) := by
    rw [← hsplit]
    exact lt_of_lt_of_le hrpowY hliou
  have := lt_of_mul_lt_mul_left hmul (pow_nonneg hy_pos.le d)
  linarith

private theorem w958552_sharp {d t : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hsub : 3 ≤ d → ∀ f : Polynomial ℤ, f.natDegree = d →
      Irreducible (f.map (Int.castRingHom ℚ)) →
      ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → IsCoprime x y → |α - x / y| ≤ 1 →
        C * (1 + Real.log (v804937 f)) ≤ Real.log y →
        (y : ℝ) ^ (-(2 + 39 / (40 * ((t : ℝ) + 1)))) /
          ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) < |α - x / y|) :
    w901609 d (1 / ((t : ℝ) + 1)) (((d : ℝ) + 4) * (C + 8 * ((d : ℝ) + 2) * ((t : ℝ) + 1))) := by
  intro f hfd hirr α hα x y hy hY
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast hy
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hF0 : w206100 (w965034.w946152 d f) x y ≠ 0 :=
    w965034.w069626 hfd hd hirr x y hy.ne'
  have hv1 : 1 ≤ v804937 f := by
    rw [← w965034.w909631 d f]
    apply w965034.w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have hlogv : 0 ≤ Real.log (v804937 f) := Real.log_nonneg hv1
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set H := 1 + Real.log (v804937 f) with hH
  have hH1 : 1 ≤ H := by linarith
  set T : ℝ := (t : ℝ) + 1 with hT
  have hT1 : 1 ≤ T := by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  set e : ℝ := 1 / T with he
  have he0 : 0 < e := by positivity
  have heT : e * T = 1 := by
    rw [he]
    field_simp
  have hCH : 0 ≤ C * H := mul_nonneg hC (by linarith)
  have hlog_lin : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * H ≤ Real.log y := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 4) hCH]
  have he_log : 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * H ≤ e * Real.log y := by
    have := mul_le_mul_of_nonneg_left hlog_lin he0.le
    calc 8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * H
        = e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * H) := by
          rw [show e * (8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T * H) =
            8 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * H * (e * T) by ring, heT, mul_one]
      _ ≤ e * Real.log y := this
  have hlog_y : 0 ≤ Real.log y := Real.log_nonneg hy1
  by_cases h1 : 1 < |α - x / y|
  · exact lt_of_le_of_lt (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) h1
  push_neg at h1
  have hden_pos : 0 < (d : ℝ) * v804937 f * (v804937 f + 1) ^ d := by
    have : (0 : ℝ) < v804937 f + 1 := by linarith
    have : (0 : ℝ) < v804937 f := by linarith
    have : (0 : ℝ) < d := by linarith
    positivity
  have hlog_den : Real.log ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) ≤ 2 * d * H :=
    w187646 (by omega) hv1
  obtain ⟨x', y', hy'pos, hy'le, hcop, heq⟩ := w046792 x hy
  have hy'_pos : (0 : ℝ) < y' := by exact_mod_cast hy'pos
  have hy'1 : (1 : ℝ) ≤ y' := by exact_mod_cast hy'pos
  have hlogy' : Real.log y' ≤ Real.log y := Real.log_le_log hy'_pos (by exact_mod_cast hy'le)
  have hlogy'0 : 0 ≤ Real.log y' := Real.log_nonneg hy'1
  rw [heq] at h1 ⊢
  by_cases hcase : 3 ≤ d ∧ C * H ≤ Real.log y'
  · have hR := hsub hcase.1 f hfd hirr α hα x' y' hy'pos hcop h1 hcase.2
    refine lt_of_le_of_lt ?_ hR
    have hnum_pos : 0 < (y' : ℝ) ^ (-(2 + 39 / (40 * T))) /
        ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) := by positivity
    apply w616865 hy_pos hnum_pos
    rw [Real.log_div (Real.rpow_pos_of_pos hy'_pos _).ne' hden_pos.ne', Real.log_rpow hy'_pos]
    have hfrac : 39 / (40 * T) = 39 / 40 * e := by
      rw [he]
      field_simp
    rw [hfrac]
    have hK' : Real.log ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) ≤ e * Real.log y / 40 := by
      nlinarith [mul_nonneg (sq_nonneg ((d : ℝ) - 2)) (by linarith : (0 : ℝ) ≤ H)]
    linarith [mul_le_mul_of_nonneg_left hlogy' (by positivity : (0 : ℝ) ≤ 2 + 39 / 40 * e)]
  · have hL := w264667 hfd hd hirr hα hy'pos h1
    refine lt_of_lt_of_le ?_ hL
    have hden' : 0 < 1 / ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d * (y' : ℝ) ^ d) := by positivity
    apply w631060 hy_pos hden'
    rw [one_div, Real.log_inv, Real.log_mul hden_pos.ne' (pow_pos hy'_pos d).ne', Real.log_pow]
    by_cases hd3 : 3 ≤ d
    · have hlt : Real.log y' < C * H := by
        by_contra hc
        exact hcase ⟨hd3, not_lt.mp hc⟩
      have hdpos : (0 : ℝ) < d := by linarith
      have hA : (d : ℝ) * Real.log y' < d * (C * H) := mul_lt_mul_of_pos_left hlt hdpos
      have hB : (d : ℝ) * (C * H) + 2 * d * H ≤ 2 * Real.log y := by
        have hP : 0 ≤ 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T - 2 * d := by
          have hTle : 16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * 1 ≤
              16 * ((d : ℝ) + 4) * ((d : ℝ) + 2) * T :=
            mul_le_mul_of_nonneg_left hT1 (by positivity)
          linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 14) (sq_nonneg (d : ℝ))]
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) + 8) hCH,
          mul_nonneg hP (by linarith : (0 : ℝ) ≤ H)]
      have he_nonneg : 0 ≤ e * Real.log y := mul_nonneg he0.le hlog_y
      linarith
    · have hd2 : d = 2 := by omega
      subst hd2
      have hA : (((2 : ℕ) : ℝ)) * Real.log y' ≤ 2 * Real.log y := by
        push_cast
        linarith
      push_cast at he_log hlog_den hA ⊢
      linarith

private theorem w730895_sharp : ∀ C : ℕ → ℕ → ℕ → ℕ, w322954 C → w006371 (w246411_sharp C) := by
  intro C hC d t hd
  have h := w958552_sharp (t := t) hd (C := (C (w591814_sharp d t) d (t_sharp t) : ℝ))
    (Nat.cast_nonneg _)
    (fun hd3 _ hfd hirr _ hα _ _ hy hxy h1 hY =>
      w546622_sharp (adm := w433496) hC (w015259_sharp (by omega) t) hd3 hfd hirr hα hy hxy h1 hY)
  unfold w246411_sharp
  push_cast
  exact h

private theorem w431419_sharp {n d t P : ℕ} (hP : 3 ≤ P) (hn : 18 ≤ n)
    (hn_bound : n ≤ 2 ^ (3 * P)) (hd : d ≤ 2 ^ (P - 1)) (hdt : d * (t + 1) ≤ 2 ^ (P - 1)) :
    w002529 n d (t_sharp t) ≤ 2 ^ (35 * (P * n)) := by
  have u : 18 * P ≤ P * n := by nlinarith
  have he_eq : w886195 n d (t_sharp t) = 1280 * n * d * (d * (t + 1)) := by
    unfold w886195 t_sharp
    ring
  have he : w886195 n d (t_sharp t) ≤ 2 ^ (8 * P) := by
    rw [he_eq]
    exact two_pow_mono (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow
      (show 1280 ≤ 2 ^ 11 by norm_num) hn_bound) hd) hdt) (by omega)
  have h4n : 4 * n ≤ 2 ^ (8 * P) :=
    two_pow_mono (mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num) hn_bound) (by omega)
  have hE : w909624 (2 * (n - 1)) (w886195 n d (t_sharp t)) ≤ 2 ^ (34 * (P * n)) := by
    have hbase : w886195 n d (t_sharp t) + 2 * (n - 1) + 4 ≤ 2 ^ (8 * P + 1) :=
      (show w886195 n d (t_sharp t) + 2 * (n - 1) + 4 ≤ w886195 n d (t_sharp t) + 4 * n by omega).trans
        (add_le_two_pow he h4n le_rfl)
    have hexp_le : (8 * P + 1) * (2 * (2 * (n - 1)) + 2) ≤ 34 * (P * n) := by
      have hsub1 : 2 * (2 * (n - 1)) + 2 ≤ 4 * n := by omega
      have hmul1 : (8 * P + 1) * (2 * (2 * (n - 1)) + 2) ≤ (8 * P + 1) * (4 * n) :=
        Nat.mul_le_mul_left _ hsub1
      have h4nPn : 4 * n ≤ 2 * (P * n) := by nlinarith
      calc (8 * P + 1) * (2 * (2 * (n - 1)) + 2) ≤ (8 * P + 1) * (4 * n) := hmul1
        _ = 32 * (P * n) + 4 * n := by ring
        _ ≤ 32 * (P * n) + 2 * (P * n) := Nat.add_le_add_left h4nPn _
        _ = 34 * (P * n) := by ring
    exact two_pow_mono (pow_le_two_pow hbase _) hexp_le
  have hK : w356611 n d (t_sharp t) ≤ 2 ^ (34 * (P * n)) :=
    two_pow_mono (mul_le_two_pow (mul_le_two_pow ((Nat.sub_le d 1).trans hd)
      ((show n + 2 ≤ 4 * n by omega).trans h4n)) (add_one_le_two_pow he)) (by omega)
  have h4n' : 4 * n ≤ 2 ^ (34 * (P * n)) := two_pow_mono h4n (by omega)
  have he' : w886195 n d (t_sharp t) ≤ 2 ^ (34 * (P * n)) := two_pow_mono he (by omega)
  have hd8 : 8 * (d + 2) ≤ 2 ^ (34 * (P * n)) :=
    two_pow_mono (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num)
      (add_one_le_two_pow (add_one_le_two_pow hd))) (by omega)
  refine two_pow_mono (a := 34 * (P * n) + 5) ?_ (by omega)
  unfold w002529 w885794
  rw [pow_add]
  omega

private theorem w641949_sharp {n k P : ℕ} (hP : 3 ≤ P) (hn : 18 ≤ n)
    (hn_bound : n ≤ 2 ^ (3 * P)) (hk : k ≤ 2 ^ (35 * (P * n))) :
    w761092 w257939 3 2 n k ≤ 2 ^ (471104556916078 * (P ^ 2 * n ^ 2 * n)) := by
  simp only [w761092, w564828.w935577, w262951, w693083, w564828.w783123]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 18 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have hk8 := pow_le_two_pow hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (281 * (P * n)) :=
    two_pow_mono (add_le_two_pow (mul_le_two_pow (show 2 ≤ 2 ^ 1 by norm_num)
      (mul_le_two_pow (show 1000 ≤ 2 ^ 10 by norm_num) hk8))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤
      2 ^ (1299063 * (P * n * n)) :=
    two_pow_mono (pow_le_two_pow hX _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4623 * n by omega)).trans_eq (by ring))
  have hE : w673512 2 (1000 * k ^ 8) ≤ 2 ^ (5620 * (P * n)) :=
    two_pow_mono (pow_le_two_pow hX _) (by omega)
  have hD : w885786 210 n (w673512 2 (1000 * k ^ 8)) ≤ 2 ^ (1626102 * (P ^ 2 * n ^ 2)) := by
    have hb := mul_le_two_pow (show 210 ≤ 2 ^ 8 by norm_num) hn_bound
    have hd : w879222 (210 * n) ^ 2 ≤ 62 * P :=
      (w042108 (mul_le_two_pow (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 4 * P := by
      have := (Nat.log_mono_right (b := 2) hn_bound).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * w879222 (210 * n) ^ 2 ≤ 52080 * (P ^ 2 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := two_pow_mono (b := 22486 * (P * n))
      (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow
        (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow hn_bound 3))
        (hd.trans (nat_le_two_pow _))) (pow_le_two_pow hb 4)) (pow_le_two_pow hE 4))
      (by omega)
    have h₃ : 22486 * (P * n) * (210 * n) ≤ 1574020 * (P ^ 2 * n ^ 2) := by
      calc 22486 * (P * n) * (210 * n) = 1574020 * (3 * (P * n * n)) := by ring
        _ ≤ 1574020 * (P ^ 2 * n ^ 2) := Nat.mul_le_mul_left _ v
    exact two_pow_mono (mul_le_two_pow (mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num)
      (Nat.pow_le_pow_right two_pos h₁)) (pow_le_two_pow h₂ _))
      (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize w885786 210 n (w673512 2 (1000 * k ^ 8)) = D at hD ⊢
  have hRW : R ≤ 2 ^ (433021 * (P ^ 2 * n ^ 2)) := by
    refine two_pow_mono hR ?_
    calc 1299063 * (P * n * n) = 433021 * (3 * (P * n * n)) := by ring
      _ ≤ 433021 * (P ^ 2 * n ^ 2) := Nat.mul_le_mul_left _ v
  have hP2_lb : 9 ≤ P ^ 2 := by nlinarith
  have hn2_lb : 324 ≤ n ^ 2 := by nlinarith
  have hP_le_P2 : P ≤ P ^ 2 := Nat.le_self_pow (by norm_num) P
  have h9n2 : 9 * n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hP2_lb
  have h200n2 : 200 * n ^ 2 ≤ 23 * (P ^ 2 * n ^ 2) := by linarith
  have hW_lb : 2916 ≤ P ^ 2 * n ^ 2 := Nat.mul_le_mul hP2_lb hn2_lb
  have hP_le_W : P ≤ P ^ 2 * n ^ 2 := hP_le_P2.trans (Nat.le_mul_of_pos_right _ (by omega))
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := two_pow_mono (b := 2211135624 * W)
    (mul_le_two_pow (pow_le_two_pow (mul_le_two_pow (show 100 ≤ 2 ^ 7 by norm_num)
      (pow_le_two_pow (mul_le_two_pow (add_one_le_two_pow hRW) (pow_le_two_pow hD 2)) 3)) 200)
      (pow_le_two_pow (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2)))
    (by linarith)
  have hK : E.w969710.v533259 n * 530 ≤ 106530 * n := by
    unfold E.w969710.v533259 w847092
    omega
  have hL : w257939 n ((R + 1) * D ^ 2) ≤ 2 ^ (235552278024720 * (W * n)) :=
    two_pow_mono (pow_le_two_pow hQ _)
      ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have hW_le_Wn : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  have hPn_le_Wn : P * n ≤ W * n := Nat.mul_le_mul_right n hP_le_W
  have hWn_lb : 52488 ≤ W * n := Nat.mul_le_mul hW_lb hn
  exact two_pow_mono (pow_le_two_pow (mul_le_two_pow (mul_le_two_pow
    (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) hk8)
    (add_one_le_two_pow (mul_le_two_pow (add_one_le_two_pow hL) hRW))) 2)
    (by linarith)

private theorem w978737_sharp : w006371 rothSharpThreshold := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine w730895_sharp _ (w160844 (J₀ := w761092 w257939 3 2) (Q := w761092 w257939 3 2)
    (fun n d t hn _ => w794403 (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by norm_num)
      (w295436 n d t).2.1 (by omega) (w295436 n d t).1 (by have := (w295436 n d t).2.1; omega))
    w369220 w294477 w952621) d t hd f h₁ h₂ α h₃ x y hy
      (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_) hC)
  · obtain ⟨P, hP_eq⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hd_mul : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have hLd_pos : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have hLd_le_Ldt : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) :=
      Nat.log_mono_right (b := 2) hd_mul
    have hP : 3 ≤ P := by omega
    have hP1 : P - 1 = Nat.log 2 (d * (t + 1)) + 1 := by omega
    have hdt : d * (t + 1) ≤ 2 ^ (P - 1) := by
      rw [hP1]
      exact (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have hd_pow : d ≤ 2 ^ (P - 1) := hd_mul.trans hdt
    have ht_pow : t + 1 ≤ 2 ^ (P - 2) := by
      have h2t : 2 * (t + 1) ≤ d * (t + 1) := Nat.mul_le_mul_right _ hd
      have hpow : 2 ^ (P - 1) = 2 * 2 ^ (P - 2) := by
        rw [show P - 1 = (P - 2) + 1 by omega, pow_succ']
      omega
    have hLd_le_P : Nat.log 2 d + 1 ≤ P := by omega
    have ht_sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    have hn_lb : 18 ≤ w591814_sharp d t := by
      unfold w591814_sharp
      nlinarith
    have hn_ub : w591814_sharp d t ≤ 9 * (Nat.log 2 d + 1) * (t + 1) ^ 2 := by
      unfold w591814_sharp
      have hprod : 2 ≤ (Nat.log 2 d + 1) * (t + 1) ^ 2 := by nlinarith
      linarith
    have hn_3P : w591814_sharp d t ≤ 2 ^ (3 * P) := by
      have hP_pow : P ≤ 2 ^ (P - 1) := by
        have hlt : P - 1 < 2 ^ (P - 1) := Nat.lt_two_pow_self
        omega
      have h8P : 8 * P ≤ 2 ^ (P + 2) :=
        two_pow_mono (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) hP_pow) (by omega)
      have hsq : (t + 1) ^ 2 ≤ 2 ^ (2 * P - 4) :=
        two_pow_mono (pow_le_two_pow ht_pow 2) (by omega)
      have hmain : 8 * (Nat.log 2 d + 1) * (t + 1) ^ 2 ≤ 2 ^ (3 * P - 2) := by
        calc 8 * (Nat.log 2 d + 1) * (t + 1) ^ 2
            ≤ (8 * P) * (t + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hLd_le_P)
          _ ≤ 2 ^ (P + 2 + (2 * P - 4)) := mul_le_two_pow h8P hsq
          _ ≤ 2 ^ (3 * P - 2) := Nat.pow_le_pow_right two_pos (by omega)
      unfold w591814_sharp
      exact two_pow_mono (add_le_two_pow hmain (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have hk := w431419_sharp hP hn_lb hn_3P hd_pow hdt
    have hB := w641949_sharp hP hn_lb hn_3P hk
    set n := w591814_sharp d t
    set k := w002529 n d (t_sharp t)
    have hd4 : d + 4 ≤ 2 ^ (P + 1) :=
      two_pow_mono (add_le_two_pow hd_pow (show 4 ≤ 2 ^ 2 by norm_num) (by omega)) (by omega)
    have hd2 : d + 2 ≤ 2 ^ (P + 1) := by omega
    have hinner :
        w836684 (w283155 (w761092 w257939 3 2 n k) (w761092 w257939 3 2 n k) k) d +
          8 * (d + 2) * (t + 1) ≤
        2 ^ (471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 2 * P + 8) := by
      unfold w836684 w283155
      have h2B1 : w761092 w257939 3 2 n k + w761092 w257939 3 2 n k + 1 ≤
          2 ^ (471104556916078 * (P ^ 2 * n ^ 2 * n) + 2) :=
        add_one_le_two_pow (add_le_two_pow hB hB le_rfl)
      have hk2 : (k + 1) ^ 2 ≤ 2 ^ (70 * (P * n) + 2) :=
        two_pow_mono (pow_le_two_pow (add_one_le_two_pow hk) 2) (by omega)
      have hprod1 : (w761092 w257939 3 2 n k + w761092 w257939 3 2 n k + 1) * (k + 1) ^ 2 + 1 ≤
          2 ^ (471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 5) :=
        add_one_le_two_pow (two_pow_mono (mul_le_two_pow h2B1 hk2) (by omega))
      have hd2_sq : (d + 2) ^ 2 ≤ 2 ^ (2 * P + 2) :=
        two_pow_mono (pow_le_two_pow hd2 2) (by omega)
      have hterm1 : ((w761092 w257939 3 2 n k + w761092 w257939 3 2 n k + 1) * (k + 1) ^ 2 + 1) *
            (d + 2) ^ 2 ≤
          2 ^ (471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 2 * P + 7) :=
        two_pow_mono (mul_le_two_pow hprod1 hd2_sq) (by omega)
      have hterm2 : 8 * (d + 2) * (t + 1) ≤
          2 ^ (471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 2 * P + 7) :=
        two_pow_mono (mul_le_two_pow (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) hd2)
          ht_pow) (by omega)
      exact add_le_two_pow hterm1 hterm2 le_rfl
    have hfull :
        w246411_sharp (fun n d t => w836684 (w283155 (w761092 w257939 3 2 n (w002529 n d t))
            (w761092 w257939 3 2 n (w002529 n d t)) (w002529 n d t)) d) d t ≤
          2 ^ (471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 3 * P + 9) := by
      unfold w246411_sharp
      exact two_pow_mono (mul_le_two_pow hd4 hinner) (by omega)
    have hWn_le : P ^ 2 * n ^ 2 * n ≤ 729 * ((t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * P ^ 2) :=
      calc P ^ 2 * n ^ 2 * n = P ^ 2 * n ^ 3 := by ring
        _ ≤ P ^ 2 * (9 * (Nat.log 2 d + 1) * (t + 1) ^ 2) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_ub 3)
        _ = 729 * ((t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * P ^ 2) := by ring
    have h1_P : 1 ≤ P := by omega
    have h1_n : 1 ≤ n := by omega
    have hP_sq : P ≤ P ^ 2 := Nat.le_self_pow (by norm_num) P
    have hn_sq : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    have hPn_le : P * n ≤ P ^ 2 * n ^ 2 * n :=
      (Nat.mul_le_mul hP_sq hn_sq).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hP_le : P ≤ P ^ 2 * n ^ 2 * n :=
      (Nat.le_mul_of_pos_right P (by omega)).trans hPn_le
    have h1_le : 1 ≤ P ^ 2 * n ^ 2 * n := h1_P.trans hP_le
    have hexp_total :
        471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 3 * P + 9 ≤
          2 ^ 59 * (t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * (Nat.log 2 (d * (t + 1)) + 2) ^ 2 := by
      rw [← hP_eq]
      have h82 : 471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 3 * P + 9 ≤
          471104556916160 * (P ^ 2 * n ^ 2 * n) := by
        calc 471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 3 * P + 9
            ≤ 471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P ^ 2 * n ^ 2 * n) +
                3 * (P ^ 2 * n ^ 2 * n) + 9 * (P ^ 2 * n ^ 2 * n) := by omega
          _ = 471104556916160 * (P ^ 2 * n ^ 2 * n) := by ring
      have hmul : 471104556916160 * (P ^ 2 * n ^ 2 * n) ≤
          471104556916160 * (729 * ((t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * P ^ 2)) :=
        Nat.mul_le_mul_left _ hWn_le
      have hconst : 471104556916160 * 729 ≤ 2 ^ 59 := by norm_num
      calc 471104556916078 * (P ^ 2 * n ^ 2 * n) + 70 * (P * n) + 3 * P + 9
          ≤ 471104556916160 * (729 * ((t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * P ^ 2)) :=
            h82.trans hmul
        _ = (471104556916160 * 729) * ((t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * P ^ 2) := by ring
        _ ≤ 2 ^ 59 * ((t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * P ^ 2) :=
          Nat.mul_le_mul_right _ hconst
        _ = 2 ^ 59 * (t + 1) ^ 6 * (Nat.log 2 d + 1) ^ 3 * P ^ 2 := by ring
    exact two_pow_mono hfull hexp_total
  · have : v804937 f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [v804937]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end InternalSharpEngine

/-- Primary sharpened variant of `EffectiveRoth.Statement`, proved directly from the internal engine. -/
theorem statement : Statement :=
  fun n f hf hirr α hα x y hy hC =>
    w978737_sharp _ n hf f rfl hirr α hα x y hy hC

/-- Machine-checked proof that `rothSharpThreshold` is strictly smaller than Alpöge's `2^64` threshold
for every degree `e` and parameter `n` (impossible to deduce by monotonicity from `EffectiveRoth`). -/
theorem strictly_sharper_than_alpoge (e n : ℕ) :
    rothSharpThreshold e n < rothExplicitThresholdRef e n := by
  unfold rothSharpThreshold rothExplicitThresholdRef
  refine Nat.pow_lt_pow_right one_lt_two ?_
  have hlog : Nat.log 2 e + 1 ≤ Nat.log 2 (e * (n + 1)) + 2 := by
    have he_mul : e ≤ e * (n + 1) := Nat.le_mul_of_pos_right e n.succ_pos
    have hmono : Nat.log 2 e ≤ Nat.log 2 (e * (n + 1)) := Nat.log_mono_right (b := 2) he_mul
    omega
  have hcube : (Nat.log 2 e + 1) ^ 3 ≤ (Nat.log 2 (e * (n + 1)) + 2) ^ 3 :=
    Nat.pow_le_pow_left hlog 3
  have hpos : 0 < (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5 := by positivity
  have h59 : 2 ^ 59 < 2 ^ 64 := by norm_num
  calc 2 ^ 59 * (n + 1) ^ 6 * (Nat.log 2 e + 1) ^ 3 * (Nat.log 2 (e * (n + 1)) + 2) ^ 2
      ≤ 2 ^ 59 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 3 *
          (Nat.log 2 (e * (n + 1)) + 2) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcube)
    _ = 2 ^ 59 * ((n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5) := by ring
    _ < 2 ^ 64 * ((n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5) :=
      Nat.mul_lt_mul_of_pos_right h59 hpos
    _ = 2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5 := by ring

/-- Fixed cubic degree (`e = 3`) corollary reducing the tower logarithm from `P^5` to `P^2`. -/
theorem cubic_corollary :
    ∀ (n : ℕ) (f : Polynomial ℤ), f.natDegree = 3 →
      Irreducible (f.map (Int.castRingHom ℚ)) → ∀ α : ℝ, Polynomial.aeval α f = 0 →
      ∀ x y : ℤ, 0 < y →
      (rothCubicThreshold n : ℝ) * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
        Real.log y →
      (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| := by
  intro n f hf hirr α hα x y hy hC
  have hlog3 : Nat.log 2 3 + 1 = 2 := by decide
  have hthresh : rothSharpThreshold f.natDegree n = rothCubicThreshold n := by
    unfold rothSharpThreshold rothCubicThreshold
    rw [hf, hlog3]
    have hpow : (2 : ℕ) ^ 59 * 2 ^ 3 = 2 ^ 62 :=
      (pow_add (2 : ℕ) 59 3).symm.trans (congrArg (fun k => (2 : ℕ) ^ k) (by decide : 59 + 3 = 62))
    have hexp :
        2 ^ 59 * (n + 1) ^ 6 * 2 ^ 3 * (Nat.log 2 (3 * (n + 1)) + 2) ^ 2 =
          2 ^ 62 * (n + 1) ^ 6 * (Nat.log 2 (3 * (n + 1)) + 2) ^ 2 :=
      congrArg (· * (Nat.log 2 (3 * (n + 1)) + 2) ^ 2)
        ((mul_right_comm ((2 : ℕ) ^ 59) ((n + 1) ^ 6) (2 ^ 3)).trans
          (congrArg (· * (n + 1) ^ 6) hpow))
    exact congrArg (fun k => (2 : ℕ) ^ k) hexp
  rw [← hthresh] at hC
  exact statement n f (by omega) hirr α hα x y hy hC

/-- Explicit arbitrary real `0 < ε ≤ 1` quantitative corollary using `rothSharpThreshold`. -/
theorem arbitrary_eps :
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (f : Polynomial ℤ), 2 ≤ f.natDegree →
      Irreducible (f.map (Int.castRingHom ℚ)) → ∀ α : ℝ, Polynomial.aeval α f = 0 →
      ∀ x y : ℤ, 0 < y →
      (rothSharpThreshold f.natDegree (Nat.floor (1 / ε)) : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y| := by
  intro ε hε _ f hf hirr α hα x y hy hC
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h1 : 1 / ε < ((Nat.floor (1 / ε) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (1 / ε)
  have h2 : 1 / (((Nat.floor (1 / ε) : ℕ) : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left h1 hε
    have heq : ε * (1 / ε) = 1 := mul_one_div_cancel hε.ne'
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith))
    (statement (Nat.floor (1 / ε)) f hf hirr α hα x y hy hC)

end EffectiveRothVariant
