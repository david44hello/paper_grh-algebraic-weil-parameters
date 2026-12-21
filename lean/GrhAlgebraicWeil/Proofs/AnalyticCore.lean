-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrhAlgebraicWeil.Defs.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace GrhAlgebraicWeil

open scoped Topology BigOperators
open Filter MeasureTheory

/-! ## Section 3 Analytic Engine: Local Units, Abel-Laplace, Pole Exclusion, Order ≤ 1 -/

theorem local_euler_and_gamma_units_proof :
    (∀ (n : ℕ) (q : ℝ) (α : Fin n → ℂ), 1 < q → (∀ j, ‖α j‖ = 1) →
      ∀ s : ℂ, 0 < s.re →
        DifferentiableAt ℂ (localEulerFactor q α) s ∧ localEulerFactor q α s ≠ 0) ∧
    (∀ (δ : ℕ), δ = 0 ∨ δ = 1 → ∀ s : ℂ, 0 < s.re →
      DifferentiableAt ℂ (fun z => gammaR (z + (δ : ℂ))) s ∧ gammaR (s + (δ : ℂ)) ≠ 0) ∧
    (∀ (m : ℤ) (s : ℂ), 0 < s.re →
      DifferentiableAt ℂ (fun z => gammaC (z + ((|m| : ℤ) : ℂ) / 2)) s ∧
        gammaC (s + ((|m| : ℤ) : ℂ) / 2) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n q α hq hα s hs
    have hq_pos : 0 < q := by linarith
    have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos)
    have hterm_ne : ∀ j : Fin n, 1 - α j * (q : ℂ) ^ (-s) ≠ 0 := by
      intro j h0
      have heq : α j * (q : ℂ) ^ (-s) = 1 := sub_eq_zero.mp h0 |>.symm
      have hnorm : ‖α j * (q : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul, hα j, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
        simp only [Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
      rw [heq, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    have hprod_ne : (∏ j : Fin n, (1 - α j * (q : ℂ) ^ (-s))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hterm_ne j
    have hprod_diff : DifferentiableAt ℂ (fun z => ∏ j : Fin n, (1 - α j * (q : ℂ) ^ (-z))) s := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          DifferentiableAt ℂ (fun z : ℂ => 1 - α j * (q : ℂ) ^ (-z)) s := by
        intro j _
        refine (differentiableAt_const (1 : ℂ)).sub ?_
        refine (differentiableAt_const (α j)).mul ?_
        exact DifferentiableAt.const_cpow (differentiableAt_id.neg) (Or.inl hq_ne)
      have hprod := DifferentiableAt.finsetProd (𝕜 := ℂ) hterm
      have heq : (∏ i : Fin n, fun z : ℂ => 1 - α i * (q : ℂ) ^ (-z)) =
          (fun z : ℂ => ∏ j : Fin n, (1 - α j * (q : ℂ) ^ (-z))) := by
        funext z
        simp [Finset.prod_apply]
      rwa [heq] at hprod
    exact ⟨hprod_diff.inv hprod_ne, inv_ne_zero hprod_ne⟩
  · intro δ hδ s hs
    have hre : 0 < ((s + (δ : ℂ)) / 2).re := by
      have : ((s + (δ : ℂ)) / 2).re = (s.re + (δ : ℝ)) / 2 := by simp
      rw [this]
      have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
      linarith
    have hnot_neg : ∀ m : ℕ, (s + (δ : ℂ)) / 2 ≠ -(m : ℂ) := by
      intro m heq
      have h1 := congr_arg Complex.re heq
      simp only [Complex.neg_re, Complex.natCast_re] at h1
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have harg_diff : DifferentiableAt ℂ (fun z : ℂ => (z + (δ : ℂ)) / 2) s :=
      (differentiableAt_id.add (differentiableAt_const _)).div_const 2
    have hpow_diff : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-(z + (δ : ℂ)) / 2)) s := by
      have hexp : DifferentiableAt ℂ (fun z : ℂ => -(z + (δ : ℂ)) / 2) s :=
        ((differentiableAt_id.add (differentiableAt_const _)).neg).div_const 2
      exact DifferentiableAt.const_cpow hexp (Or.inl hpi_ne)
    have hgam_diff : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma ((z + (δ : ℂ)) / 2)) s :=
      (Complex.differentiableAt_Gamma _ hnot_neg).comp s harg_diff
    constructor
    · exact hpow_diff.mul hgam_diff
    · unfold gammaR
      refine mul_ne_zero ?_ (Complex.Gamma_ne_zero hnot_neg)
      rw [Complex.cpow_def_of_ne_zero hpi_ne]
      exact Complex.exp_ne_zero _
  · intro m s hs
    have hm_nonneg : (0 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg m
    have hre : 0 < (s + ((|m| : ℤ) : ℂ) / 2).re := by
      have : (s + ((|m| : ℤ) : ℂ) / 2).re = s.re + ((|m| : ℤ) : ℝ) / 2 := by simp
      rw [this]
      linarith
    have hnot_neg : ∀ k : ℕ, s + ((|m| : ℤ) : ℂ) / 2 ≠ -(k : ℂ) := by
      intro k heq
      have h1 := congr_arg Complex.re heq
      simp only [Complex.neg_re, Complex.natCast_re] at h1
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
    have harg_diff : DifferentiableAt ℂ (fun z : ℂ => z + ((|m| : ℤ) : ℂ) / 2) s :=
      differentiableAt_id.add (differentiableAt_const _)
    have hpow_diff :
        DifferentiableAt ℂ (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) ^ (-(z + ((|m| : ℤ) : ℂ) / 2))) s :=
      DifferentiableAt.const_cpow harg_diff.neg (Or.inl h2pi_ne)
    have hgam_diff :
        DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + ((|m| : ℤ) : ℂ) / 2)) s :=
      (Complex.differentiableAt_Gamma _ hnot_neg).comp s harg_diff
    constructor
    · exact ((differentiableAt_const (2 : ℂ)).mul hpow_diff).mul hgam_diff
    · unfold gammaC
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Complex.Gamma_ne_zero hnot_neg)
      rw [Complex.cpow_def_of_ne_zero h2pi_ne]
      exact Complex.exp_ne_zero _

theorem partial_summation_poly_bound_proof :
    (∀ (S : ℝ → ℂ) (K X : ℝ), 0 ≤ K → 0 ≤ X →
      IntervalIntegrable S volume 0 X →
      (∀ y ∈ Set.Icc 0 X, ‖S y‖ ≤ K * (1 + y) ^ 3) →
      ‖∫ y in (0 : ℝ)..X, S y‖ ≤ K * (1 + X) ^ 4) ∧
    (∀ (A : ℝ → ℂ) (C X : ℝ), 0 ≤ C → 0 ≤ X →
      ‖A (Real.exp X)‖ ≤ C * Real.sqrt (Real.exp X) * (Real.log (2 * Real.exp X)) ^ 2 →
      Real.exp (-X / 2) * ‖A (Real.exp X)‖ ≤ C * (X + Real.log 2) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro S K X hK hX _ hS
    have hconst : ∀ y ∈ Set.uIoc (0 : ℝ) X, ‖S y‖ ≤ K * (1 + X) ^ 3 := by
      intro y hy
      rw [Set.uIoc_of_le hX] at hy
      have hy_mem : y ∈ Set.Icc (0 : ℝ) X := ⟨le_of_lt hy.1, hy.2⟩
      have hy0 : 0 ≤ 1 + y := by linarith [hy.1]
      calc ‖S y‖ ≤ K * (1 + y) ^ 3 := hS y hy_mem
        _ ≤ K * (1 + X) ^ 3 := by
            gcongr
            exact hy.2
    calc ‖∫ y in (0 : ℝ)..X, S y‖
        ≤ (K * (1 + X) ^ 3) * |X - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hconst
      _ = K * (1 + X) ^ 3 * X := by rw [sub_zero, abs_of_nonneg hX]
      _ ≤ K * (1 + X) ^ 3 * (1 + X) := by
          have h1 : 0 ≤ K * (1 + X) ^ 3 := by positivity
          nlinarith
      _ = K * (1 + X) ^ 4 := by ring
  · intro A C X hC hX hA
    have hsqrt : Real.sqrt (Real.exp X) = Real.exp (X / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1
      ring
    have hlog : Real.log (2 * Real.exp X) = X + Real.log 2 := by
      rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos X)), Real.log_exp, add_comm]
    have hexp_mul : Real.exp (-X / 2) * Real.exp (X / 2) = 1 := by
      rw [← Real.exp_add]
      have : -X / 2 + X / 2 = 0 := by ring
      rw [this, Real.exp_zero]
    rw [hsqrt, hlog] at hA
    calc Real.exp (-X / 2) * ‖A (Real.exp X)‖
        ≤ Real.exp (-X / 2) * (C * Real.exp (X / 2) * (X + Real.log 2) ^ 2) := by
          gcongr
      _ = C * (Real.exp (-X / 2) * Real.exp (X / 2)) * (X + Real.log 2) ^ 2 := by ring
      _ = C * (X + Real.log 2) ^ 2 := by rw [hexp_mul, mul_one]

private lemma integrableOn_linear_exp_complex (y : ℝ) (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (fun X : ℝ => ((X - y : ℝ) : ℂ) * Complex.exp (-z * (X : ℂ)))
      (Set.Ioi y) volume := by
  have hhalf : 0 < z.re / 2 := by linarith
  have hneg : -(z.re / 2) < 0 := by linarith
  have hdom_int :
      IntegrableOn (fun X : ℝ => ((2 / z.re) * Real.exp (-(z.re / 2) * y)) *
        Real.exp (-(z.re / 2) * X)) (Set.Ioi y) volume :=
    (integrableOn_exp_mul_Ioi hneg y).const_mul _
  refine hdom_int.mono' ?_ ?_
  · exact ((Continuous.aestronglyMeasurable (by continuity))).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    have hXy : 0 < X - y := sub_pos.mpr hX
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hXy), Complex.norm_exp]
    have hre : (-z * (X : ℂ)).re = -z.re * X := by simp
    rw [hre]
    have hexp_le : (z.re / 2) * (X - y) ≤ Real.exp ((z.re / 2) * (X - y)) :=
      le_trans (by linarith) (Real.add_one_le_exp ((z.re / 2) * (X - y)))
    have h1 : X - y ≤ (2 / z.re) * Real.exp ((z.re / 2) * (X - y)) := by
      have := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ 2 / z.re)
      have hcancel : (2 / z.re) * ((z.re / 2) * (X - y)) = X - y := by field_simp
      linarith
    calc (X - y) * Real.exp (-z.re * X)
        ≤ ((2 / z.re) * Real.exp ((z.re / 2) * (X - y))) * Real.exp (-z.re * X) := by
          gcongr
      _ = ((2 / z.re) * Real.exp (-(z.re / 2) * y)) * Real.exp (-(z.re / 2) * X) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2
          ring

private lemma tendsto_linear_exp_zero (y : ℝ) (z : ℂ) (hz : 0 < z.re) :
    Tendsto
      (fun X : ℝ => -((((X - y : ℝ) : ℂ) / z + 1 / z ^ 2) * Complex.exp (-z * (X : ℂ))))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun X : ℝ => ((X : ℝ) : ℂ) * Complex.exp (-z * (X : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun X : ℝ => ‖((X : ℝ) : ℂ) * Complex.exp (-z * (X : ℂ))‖) =ᶠ[atTop]
        (fun X : ℝ => (1 / z.re) * ((z.re * X) ^ 1 * Real.exp (-(z.re * X)))) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX, Complex.norm_exp]
      have hre : (-z * (X : ℂ)).re = -(z.re * X) := by simp
      rw [hre, pow_one]
      field_simp
    rw [tendsto_congr' hnorm]
    have hbase : Tendsto (fun u : ℝ => u ^ 1 * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp : Tendsto (fun X : ℝ => (z.re * X) ^ 1 * Real.exp (-(z.re * X))) atTop (𝓝 0) :=
      hbase.comp (tendsto_id.const_mul_atTop hz)
    simpa using hcomp.const_mul (1 / z.re)
  have h2 : Tendsto (fun X : ℝ => Complex.exp (-z * (X : ℂ))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun X : ℝ => ‖Complex.exp (-z * (X : ℂ))‖) =
        (fun X : ℝ => Real.exp (-(z.re * X))) := by
      funext X
      rw [Complex.norm_exp]
      congr 1
      simp
    rw [hnorm]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
  have heq :
      (fun X : ℝ => -((((X - y : ℝ) : ℂ) / z + 1 / z ^ 2) * Complex.exp (-z * (X : ℂ)))) =
      (fun X : ℝ => -(1 / z) * (((X : ℝ) : ℂ) * Complex.exp (-z * (X : ℂ))) +
        (((y : ℂ) / z - 1 / z ^ 2) * Complex.exp (-z * (X : ℂ)))) := by
    funext X
    push_cast
    ring
  rw [heq]
  have hlim := (h1.const_mul (-(1 / z))).add (h2.const_mul ((y : ℂ) / z - 1 / z ^ 2))
  simp only [mul_zero, add_zero] at hlim
  exact hlim

theorem laplace_kernel_and_linear_integrals_proof :
    (∀ (y : ℝ) (z : ℂ), 0 ≤ y → 0 < z.re →
      ∫ X in Set.Ioi y, ((X - y : ℝ) : ℂ) * Complex.exp (-z * (X : ℂ)) =
        Complex.exp (-z * (y : ℂ)) / z ^ 2) ∧
    (∀ z : ℝ, 0 < z →
      z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), X * Real.exp (-z * X) = 1) := by
  have hpart1 : ∀ (y : ℝ) (z : ℂ), 0 ≤ y → 0 < z.re →
      ∫ X in Set.Ioi y, ((X - y : ℝ) : ℂ) * Complex.exp (-z * (X : ℂ)) =
        Complex.exp (-z * (y : ℂ)) / z ^ 2 := by
    intro y z _ hz
    have hz_ne : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
    let F : ℝ → ℂ := fun X =>
      -((((X - y : ℝ) : ℂ) / z + 1 / z ^ 2) * Complex.exp (-z * (X : ℂ)))
    have hderiv : ∀ X ∈ Set.Ici y,
        HasDerivAt F (((X - y : ℝ) : ℂ) * Complex.exp (-z * (X : ℂ))) X := by
      intro X _
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) X := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => ((t - y : ℝ) : ℂ) / z + 1 / z ^ 2) (1 / z) X := by
        have hsub : HasDerivAt (fun t : ℝ => ((t : ℂ) - (y : ℂ)) / z + 1 / z ^ 2) (1 / z) X := by
          simpa using ((hof.sub_const (y : ℂ)).div_const z).add_const (1 / z ^ 2)
        simpa [Complex.ofReal_sub] using hsub
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
          (Complex.exp (-z * (X : ℂ)) * (-z)) X := by
        have harg : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) X := by
          simpa using hof.const_mul (-z)
        exact harg.cexp
      have hprod := (hlin.mul hexp).neg
      convert hprod using 1
      field_simp [hz_ne]
      ring
    have hint := integrableOn_linear_exp_complex y z hz
    have htend := tendsto_linear_exp_zero y z hz
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    rw [hval]
    dsimp [F]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨hpart1, ?_⟩
  intro z hz
  have hc := hpart1 0 (z : ℂ) le_rfl (by simpa using hz)
  simp only [sub_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hc
  have hint_real : IntegrableOn (fun X : ℝ => X * Real.exp (-z * X)) (Set.Ioi 0) volume := by
    have h1 := integrableOn_linear_exp_complex 0 (z : ℂ) (by simpa using hz)
    have h2 : Integrable (fun X : ℝ => (Complex.reCLM) (((X - 0 : ℝ) : ℂ) * Complex.exp (-(z : ℂ) * (X : ℂ))))
        (volume.restrict (Set.Ioi 0)) :=
      Complex.reCLM.integrable_comp h1
    refine h2.congr (ae_of_all _ fun X => ?_)
    simp only [Complex.reCLM_apply, sub_zero]
    rw [show -(z : ℂ) * (X : ℂ) = ((-z * X : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcast :
      ∫ X in Set.Ioi (0 : ℝ), ((X : ℝ) : ℂ) * Complex.exp (-(z : ℂ) * (X : ℂ)) =
        ((∫ X in Set.Ioi (0 : ℝ), X * Real.exp (-z * X) : ℝ) : ℂ) := by
    have hfun : (fun X : ℝ => ((X : ℝ) : ℂ) * Complex.exp (-(z : ℂ) * (X : ℂ))) =
        (fun X : ℝ => ((X * Real.exp (-z * X) : ℝ) : ℂ)) := by
      funext X
      rw [show -(z : ℂ) * (X : ℂ) = ((-z * X : ℝ) : ℂ) by push_cast; ring]
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [hfun]
    exact Complex.ofRealCLM.integral_comp_comm hint_real
  rw [hcast] at hc
  have hre := congr_arg Complex.re hc
  have hre_rhs : (1 / (z : ℂ) ^ 2).re = 1 / z ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [Complex.ofReal_re, hre_rhs] at hre
  rw [hre]
  field_simp [ne_of_gt hz]

theorem abel_laplace_real_part_bound_proof
    (P : ℝ → ℂ) (z M : ℝ) (hz : 0 < z)
    (hint : IntegrableOn (fun X : ℝ => Real.exp (-z * X) • P X) (Set.Ioi 0) volume)
    (hbound : ∀ X : ℝ, 0 ≤ X → (P X).re ≤ M * X) :
    ((z : ℂ) ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) • P X).re ≤ M := by
  have hre_mul :
      ((z : ℂ) ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) • P X).re =
        z ^ 2 * (∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) • P X).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hre_mul]
  have hre_int :
      (∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) • P X).re =
        ∫ X in Set.Ioi (0 : ℝ), (Real.exp (-z * X) • P X).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre_int]
  have hint_lhs : IntegrableOn (fun X : ℝ => (Real.exp (-z * X) • P X).re) (Set.Ioi 0) volume :=
    Complex.reCLM.integrable_comp hint
  have hint_base : IntegrableOn (fun X : ℝ => X * Real.exp (-z * X)) (Set.Ioi 0) volume := by
    have h1 := integrableOn_linear_exp_complex 0 (z : ℂ) (by simpa using hz)
    have h2 : Integrable (fun X : ℝ => (Complex.reCLM) (((X - 0 : ℝ) : ℂ) * Complex.exp (-(z : ℂ) * (X : ℂ))))
        (volume.restrict (Set.Ioi 0)) :=
      Complex.reCLM.integrable_comp h1
    refine h2.congr (ae_of_all _ fun X => ?_)
    simp only [Complex.reCLM_apply, sub_zero]
    rw [show -(z : ℂ) * (X : ℂ) = ((-z * X : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_rhs :
      IntegrableOn (fun X : ℝ => M * (X * Real.exp (-z * X))) (Set.Ioi 0) volume :=
    hint_base.const_mul M
  have hmono :
      ∫ X in Set.Ioi (0 : ℝ), (Real.exp (-z * X) • P X).re ≤
        ∫ X in Set.Ioi (0 : ℝ), M * (X * Real.exp (-z * X)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi ?_
    intro X hX
    have hX0 : 0 ≤ X := le_of_lt hX
    rw [Complex.real_smul, Complex.re_ofReal_mul]
    have hexp : 0 ≤ Real.exp (-z * X) := le_of_lt (Real.exp_pos _)
    calc Real.exp (-z * X) * (P X).re
        ≤ Real.exp (-z * X) * (M * X) := mul_le_mul_of_nonneg_left (hbound X hX0) hexp
      _ = M * (X * Real.exp (-z * X)) := by ring
  rw [MeasureTheory.integral_const_mul] at hmono
  have hlin := laplace_kernel_and_linear_integrals_proof.2 z hz
  calc z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), (Real.exp (-z * X) • P X).re
      ≤ z ^ 2 * (M * ∫ X in Set.Ioi (0 : ℝ), X * Real.exp (-z * X)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = M * (z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), X * Real.exp (-z * X)) := by ring
    _ = M := by rw [hlin, mul_one]

private lemma hasDerivAt_log_norm_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log ‖f x‖) (f' / f t).re t := by
  have hre : HasDerivAt (fun x : ℝ => (f x).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun x : ℝ => (f x).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : HasDerivAt (fun x : ℝ => (f x).re ^ 2 + (f x).im ^ 2)
      (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
    have h1 := hre.pow 2
    have h2 := him.pow 2
    convert h1.add h2 using 1
    ring
  have hpos : 0 < (f t).re ^ 2 + (f t).im ^ 2 := by
    have hns : (f t).re ^ 2 + (f t).im ^ 2 = Complex.normSq (f t) := by
      rw [Complex.normSq_apply]; ring
    rw [hns]
    exact Complex.normSq_pos.mpr hne
  have hlog : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((f x).re ^ 2 + (f x).im ^ 2))
      ((1 / 2 : ℝ) * ((2 * (f t).re * f'.re + 2 * (f t).im * f'.im) /
        ((f t).re ^ 2 + (f t).im ^ 2))) t :=
    (hsq.log (ne_of_gt hpos)).const_mul (1 / 2 : ℝ)
  have hfun_eq : (fun x : ℝ => (1 / 2 : ℝ) * Real.log ((f x).re ^ 2 + (f x).im ^ 2)) =
      (fun x : ℝ => Real.log ‖f x‖) := by
    funext x
    have hns : (f x).re ^ 2 + (f x).im ^ 2 = ‖f x‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hns, Real.log_pow]
    ring
  rw [hfun_eq] at hlog
  convert hlog using 1
  rw [Complex.div_re, Complex.normSq_apply]
  field_simp [ne_of_gt hpos]

theorem exclude_critical_line_pole_proof
    (Lambda E B : ℂ → ℂ) (α M : ℝ) (m : ℤ)
    (horder : HasLaurentOrderAt Lambda (1 / 2 + Complex.I * α) m)
    (hE_an : AnalyticAt ℂ E (1 / 2 + Complex.I * α))
    (hE_ne : E (1 / 2 + Complex.I * α) ≠ 0)
    (hB_holo : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ B s)
    (hB_ne : ∀ s : ℂ, 1 / 2 < s.re → B s ≠ 0)
    (hfac : ∀ s : ℂ, 1 / 2 < s.re → Lambda s = E s * B s)
    (hbound : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, 0 < z → z < δ →
      (-(deriv B (1 / 2 + Complex.I * α + z) / B (1 / 2 + Complex.I * α + z))).re ≤ M) :
    0 ≤ m := by
  by_contra hm_neg
  push Not at hm_neg
  set s₀ : ℂ := 1 / 2 + Complex.I * α
  obtain ⟨δ, hδ_pos, hbd⟩ := hbound
  -- Step 1: Monotonicity of φ(t) = log ‖B(s₀ + t)‖ + M * t on (0, δ)
  let φ : ℝ → ℝ := fun t => Real.log ‖B (s₀ + (t : ℂ))‖ + M * t
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      HasDerivAt φ ((deriv B (s₀ + (t : ℂ)) / B (s₀ + (t : ℂ))).re + M) t := by
    intro t ht
    have hre : 1 / 2 < (s₀ + (t : ℂ)).re := by
      simp [s₀, ht.1]
    have hB_t : HasDerivAt (fun x : ℝ => B (s₀ + (x : ℂ))) (deriv B (s₀ + (t : ℂ))) t := by
      have h1 : HasDerivAt (fun w : ℂ => B (s₀ + w)) (deriv B (s₀ + (t : ℂ))) (t : ℂ) :=
        (hB_holo _ hre).hasDerivAt.comp_const_add s₀ (t : ℂ)
      exact h1.comp_ofReal
    have hlog := hasDerivAt_log_norm_of_hasDerivAt hB_t (hB_ne _ hre)
    have hlin : HasDerivAt (fun x : ℝ => M * x) M t := by
      simpa using (hasDerivAt_id t).const_mul M
    exact hlog.add hlin
  have hφ_mono : MonotoneOn φ (Set.Ioo (0 : ℝ) δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 δ)
    · exact fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) δ := interior_subset ht
      rw [(hφ_deriv t ht').deriv]
      have h1 := hbd t ht'.1 ht'.2
      simp only [Complex.neg_re] at h1
      linarith
  let z₀ : ℝ := δ / 2
  have hz₀_mem : z₀ ∈ Set.Ioo (0 : ℝ) δ := ⟨by dsimp [z₀]; linarith, by dsimp [z₀]; linarith⟩
  let C_B : ℝ := Real.exp (φ z₀ + |M| * z₀)
  have hC_B_pos : 0 < C_B := Real.exp_pos _
  have hB_upper : ∀ z : ℝ, 0 < z → z ≤ z₀ → ‖B (s₀ + (z : ℂ))‖ ≤ C_B := by
    intro z hz hzz₀
    have hz_mem : z ∈ Set.Ioo (0 : ℝ) δ := ⟨hz, lt_of_le_of_lt hzz₀ hz₀_mem.2⟩
    have hle : φ z ≤ φ z₀ := hφ_mono hz_mem hz₀_mem hzz₀
    have hlog_le : Real.log ‖B (s₀ + (z : ℂ))‖ ≤ φ z₀ + |M| * z₀ := by
      have hMz : -M * z ≤ |M| * z₀ := by
        have h1 : -M ≤ |M| := neg_le_abs M
        nlinarith [abs_nonneg M]
      dsimp [φ] at hle
      linarith
    have hB_pos : 0 < ‖B (s₀ + (z : ℂ))‖ := norm_pos_iff.mpr (hB_ne _ (by simp [s₀, hz]))
    calc ‖B (s₀ + (z : ℂ))‖ = Real.exp (Real.log ‖B (s₀ + (z : ℂ))‖) :=
          (Real.exp_log hB_pos).symm
      _ ≤ Real.exp (φ z₀ + |M| * z₀) := Real.exp_le_exp.mpr hlog_le
  -- Step 2: Blowup of ‖Lambda (s₀ + z)‖ / ‖E (s₀ + z)‖ for m < 0
  obtain ⟨g, hg_ana, hg_ne, hgev, _⟩ := horder
  have hadd_cont : ContinuousAt (fun z : ℝ => s₀ + (z : ℂ)) 0 := by fun_prop
  have hadd_zero : s₀ + ((0 : ℝ) : ℂ) = s₀ := by simp
  have h1 : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), Lambda (s₀ + (z : ℂ)) = ((z : ℂ)) ^ m * g (s₀ + (z : ℂ)) := by
    have htend : Tendsto (fun z : ℝ => s₀ + (z : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] s₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun z : ℝ => s₀ + (z : ℂ)) (𝓝 (0 : ℝ)) (𝓝 s₀) := by
          simpa [hadd_zero] using hadd_cont.tendsto
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        exact ne_of_gt hz
    filter_upwards [htend.eventually hgev] with z hz
    simpa [add_sub_cancel_left] using hz
  have h2 : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), ‖g s₀‖ / 2 ≤ ‖g (s₀ + (z : ℂ))‖ := by
    have hcomp : ContinuousAt (fun z : ℝ => g (s₀ + (z : ℂ))) 0 :=
      ContinuousAt.comp (f := fun z : ℝ => s₀ + (z : ℂ)) (g := g)
        (by simpa [hadd_zero] using hg_ana.continuousAt) hadd_cont
    have hc : ContinuousAt (fun z : ℝ => ‖g (s₀ + (z : ℂ))‖) 0 := hcomp.norm
    have hlt : ‖g s₀‖ / 2 < ‖g (s₀ + ((0 : ℝ) : ℂ))‖ := by
      simp only [Complex.ofReal_zero, add_zero]
      have : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg_ne
      linarith
    exact ((hc.eventually (Ioi_mem_nhds hlt)).mono fun _ h => le_of_lt h).filter_mono
      nhdsWithin_le_nhds
  have h3 : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), ‖E (s₀ + (z : ℂ))‖ ≤ 2 * ‖E s₀‖ := by
    have hcomp : ContinuousAt (fun z : ℝ => E (s₀ + (z : ℂ))) 0 :=
      ContinuousAt.comp (f := fun z : ℝ => s₀ + (z : ℂ)) (g := E)
        (by simpa [hadd_zero] using hE_an.continuousAt) hadd_cont
    have hc : ContinuousAt (fun z : ℝ => ‖E (s₀ + (z : ℂ))‖) 0 := hcomp.norm
    have hlt : ‖E (s₀ + ((0 : ℝ) : ℂ))‖ < 2 * ‖E s₀‖ := by
      simp only [Complex.ofReal_zero, add_zero]
      have : 0 < ‖E s₀‖ := norm_pos_iff.mpr hE_ne
      linarith
    exact ((hc.eventually (Iio_mem_nhds hlt)).mono fun _ h => le_of_lt h).filter_mono
      nhdsWithin_le_nhds
  set k : ℕ := (-m).toNat
  have hk_pos : 1 ≤ k := by omega
  have hm_eq : m = -(k : ℤ) := by omega
  have h4 : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ),
      z < min z₀ 1 ∧ z * (2 * ‖E s₀‖ * C_B + 1) < ‖g s₀‖ / 2 := by
    have hmin_pos : 0 < min z₀ 1 := lt_min hz₀_mem.1 zero_lt_one
    have hg_pos : 0 < ‖g s₀‖ / 2 := half_pos (norm_pos_iff.mpr hg_ne)
    have hdenom_pos : 0 < 2 * ‖E s₀‖ * C_B + 1 := by positivity
    have hlim : 0 < min (min z₀ 1) ((‖g s₀‖ / 2) / (2 * ‖E s₀‖ * C_B + 1)) :=
      lt_min hmin_pos (div_pos hg_pos hdenom_pos)
    filter_upwards [Ioo_mem_nhdsGT hlim] with z hz
    have hlt1 : z < min z₀ 1 := lt_of_lt_of_le hz.2 (min_le_left _ _)
    have hlt2 : z < (‖g s₀‖ / 2) / (2 * ‖E s₀‖ * C_B + 1) :=
      lt_of_lt_of_le hz.2 (min_le_right _ _)
    exact ⟨hlt1, (lt_div_iff₀ hdenom_pos).mp hlt2⟩
  have hpos_ev : ∀ᶠ z : ℝ in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨z, hz_pos, hlam, hg_lb, hE_ub, hz_small⟩ :=
    (hpos_ev.and (h1.and (h2.and (h3.and h4)))).exists
  have hz_le_z0 : z ≤ z₀ := le_of_lt (lt_of_lt_of_le hz_small.1 (min_le_left _ _))
  have hz_lt_1 : z < 1 := lt_of_lt_of_le hz_small.1 (min_le_right _ _)
  have hre_z : 1 / 2 < (s₀ + (z : ℂ)).re := by simp [s₀, hz_pos]
  have hnorm_lam : ‖Lambda (s₀ + (z : ℂ))‖ = (z ^ k)⁻¹ * ‖g (s₀ + (z : ℂ))‖ := by
    rw [hlam, norm_mul, hm_eq, zpow_neg, zpow_natCast, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hz_pos)]
  have hnorm_fac : ‖Lambda (s₀ + (z : ℂ))‖ = ‖E (s₀ + (z : ℂ))‖ * ‖B (s₀ + (z : ℂ))‖ := by
    rw [hfac _ hre_z, norm_mul]
  have hzk_le : z ^ k ≤ z := by
    have : z ^ k ≤ z ^ 1 := pow_le_pow_of_le_one (le_of_lt hz_pos) (le_of_lt hz_lt_1) hk_pos
    simpa using this
  have hinv_ge : z⁻¹ ≤ (z ^ k)⁻¹ :=
    inv_anti₀ (pow_pos hz_pos k) hzk_le
  have hlb : z⁻¹ * (‖g s₀‖ / 2) ≤ ‖Lambda (s₀ + (z : ℂ))‖ := by
    rw [hnorm_lam]
    calc z⁻¹ * (‖g s₀‖ / 2) ≤ (z ^ k)⁻¹ * (‖g s₀‖ / 2) :=
          mul_le_mul_of_nonneg_right hinv_ge (by positivity)
      _ ≤ (z ^ k)⁻¹ * ‖g (s₀ + (z : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hg_lb (by positivity)
  have hub : ‖Lambda (s₀ + (z : ℂ))‖ ≤ 2 * ‖E s₀‖ * C_B := by
    rw [hnorm_fac]
    exact mul_le_mul hE_ub (hB_upper z hz_pos hz_le_z0) (norm_nonneg _) (by positivity)
  have hcontra : ‖g s₀‖ / 2 ≤ z * (2 * ‖E s₀‖ * C_B) := by
    have hcomb := le_trans hlb hub
    have := mul_le_mul_of_nonneg_left hcomb (le_of_lt hz_pos)
    rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hz_pos), one_mul] at this
  linarith [hz_small.2]

theorem poisson_kernel_bound_three_proof (r : ℝ) (u w : ℂ)
    (hr : 0 < r) (hu : ‖u‖ = 2 * r) (hw : ‖w‖ ≤ r) :
    ((2 * r) ^ 2 - ‖w‖ ^ 2) / ‖u - w‖ ^ 2 ≤ (2 * r + ‖w‖) / (2 * r - ‖w‖) ∧
    (2 * r + ‖w‖) / (2 * r - ‖w‖) ≤ 3 := by
  have hdiff_pos : 0 < 2 * r - ‖w‖ := by linarith
  have hrev : 2 * r - ‖w‖ ≤ ‖u - w‖ := by
    rw [← hu]
    exact norm_sub_norm_le u w
  have hsq : (2 * r - ‖w‖) ^ 2 ≤ ‖u - w‖ ^ 2 := by
    nlinarith [norm_nonneg (u - w)]
  have hnum_nonneg : 0 ≤ (2 * r) ^ 2 - ‖w‖ ^ 2 := by
    have : 0 ≤ ‖w‖ := norm_nonneg w
    nlinarith
  constructor
  · calc ((2 * r) ^ 2 - ‖w‖ ^ 2) / ‖u - w‖ ^ 2
        ≤ ((2 * r) ^ 2 - ‖w‖ ^ 2) / (2 * r - ‖w‖) ^ 2 :=
          div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hdiff_pos) hsq
      _ = (2 * r + ‖w‖) / (2 * r - ‖w‖) := by
          have hne : 2 * r - ‖w‖ ≠ 0 := ne_of_gt hdiff_pos
          field_simp [hne]
          ring
  · rw [div_le_iff₀ hdiff_pos]
    linarith

private lemma log_le_rpow_div (y a : ℝ) (hy : 0 < y) (ha : 0 < a) :
    Real.log y ≤ y ^ a / a := by
  have h1 : a * Real.log y = Real.log (y ^ a) := (Real.log_rpow hy a).symm
  have h2 : Real.log (y ^ a) ≤ y ^ a :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy a)) (by linarith)
  rw [le_div_iff₀ ha, mul_comm]
  linarith

private lemma order_at_most_one_of_r_log_r_aux (f : ℂ → ℂ) (K C₀ : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ s : ℂ, Real.log (max 1 ‖f s‖) ≤ K * (1 + ‖s‖) * Real.log (2 + ‖s‖) + C₀) :
    OrderAtMostOne f := by
  intro ε hε
  set a : ℝ := ε / 2
  have ha : 0 < a := half_pos hε
  set M : ℝ := (K / a) * (2 : ℝ) ^ (1 + a) + 1
  have hM_pos : 0 < M := by positivity
  set X₀ : ℝ := max 2 (M ^ (1 / a))
  have hX₀_ge2 : 2 ≤ X₀ := le_max_left _ _
  have hX₀_nonneg : 0 ≤ X₀ := by linarith
  set D : ℝ := max C₀ (K * (1 + X₀) * Real.log (2 + X₀) + C₀)
  refine ⟨Real.exp D, Real.exp_pos D, ?_⟩
  intro s
  set x : ℝ := ‖s‖
  have hx : 0 ≤ x := norm_nonneg s
  have hkey : K * (1 + x) * Real.log (2 + x) + C₀ ≤ D + x ^ (1 + ε) := by
    by_cases hle : x ≤ X₀
    · have hlog_mono : Real.log (2 + x) ≤ Real.log (2 + X₀) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_nonneg : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
      have hprod : K * (1 + x) * Real.log (2 + x) ≤ K * (1 + X₀) * Real.log (2 + X₀) := by
        calc K * (1 + x) * Real.log (2 + x)
            ≤ K * (1 + X₀) * Real.log (2 + x) := by gcongr
          _ ≤ K * (1 + X₀) * Real.log (2 + X₀) := by gcongr
      have hD : K * (1 + X₀) * Real.log (2 + X₀) + C₀ ≤ D := le_max_right _ _
      have hrpow_nn : 0 ≤ x ^ (1 + ε) := Real.rpow_nonneg hx _
      linarith
    · push Not at hle
      have hx2 : 2 ≤ x := le_of_lt (lt_of_le_of_lt hX₀_ge2 hle)
      have hx_pos : 0 < x := by linarith
      have h2x_pos : 0 < 2 + x := by linarith
      have hlog : Real.log (2 + x) ≤ (2 + x) ^ a / a := log_le_rpow_div (2 + x) a h2x_pos ha
      have h1 : K * (1 + x) * Real.log (2 + x) ≤ (K / a) * (2 + x) ^ (1 + a) := by
        have hstep1 : K * (1 + x) * Real.log (2 + x) ≤ K * (2 + x) * ((2 + x) ^ a / a) := by
          calc K * (1 + x) * Real.log (2 + x)
              ≤ K * (2 + x) * Real.log (2 + x) := by
                have : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
                gcongr
                linarith
            _ ≤ K * (2 + x) * ((2 + x) ^ a / a) := by gcongr
        have hpow : (2 + x) ^ (1 + a) = (2 + x) * (2 + x) ^ a := by
          rw [Real.rpow_add h2x_pos, Real.rpow_one]
        rw [hpow]
        linarith [show K * (2 + x) * ((2 + x) ^ a / a) = (K / a) * ((2 + x) * (2 + x) ^ a) by ring]
      have h2 : (2 + x) ^ (1 + a) ≤ (2 : ℝ) ^ (1 + a) * x ^ (1 + a) := by
        calc (2 + x) ^ (1 + a) ≤ (2 * x) ^ (1 + a) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (1 + a) * x ^ (1 + a) :=
              Real.mul_rpow (by positivity) hx
      have h3 : M ≤ x ^ a := by
        have hM_le : M ^ (1 / a) ≤ x := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hle)
        calc M = (M ^ (1 / a)) ^ a := by
              rw [← Real.rpow_mul (le_of_lt hM_pos), one_div_mul_cancel (ne_of_gt ha), Real.rpow_one]
          _ ≤ x ^ a := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hM_pos) _) hM_le (le_of_lt ha)
      have h4 : (K / a) * (2 + x) ^ (1 + a) ≤ x ^ (1 + ε) := by
        have hK_le_M : (K / a) * (2 : ℝ) ^ (1 + a) ≤ M := by dsimp [M]; linarith
        have hsplit : x ^ (1 + ε) = x ^ a * x ^ (1 + a) := by
          rw [← Real.rpow_add hx_pos]
          congr 1
          dsimp [a]
          ring
        rw [hsplit]
        calc (K / a) * (2 + x) ^ (1 + a)
            ≤ (K / a) * ((2 : ℝ) ^ (1 + a) * x ^ (1 + a)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ((K / a) * (2 : ℝ) ^ (1 + a)) * x ^ (1 + a) := by ring
          _ ≤ M * x ^ (1 + a) :=
              mul_le_mul_of_nonneg_right hK_le_M (Real.rpow_nonneg hx _)
          _ ≤ x ^ a * x ^ (1 + a) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hx _)
      have hC0_le : C₀ ≤ D := le_max_left _ _
      linarith
  have hmax_pos : 0 < max 1 ‖f s‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc ‖f s‖ ≤ max 1 ‖f s‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖f s‖)) := (Real.exp_log hmax_pos).symm
    _ ≤ Real.exp (D + x ^ (1 + ε)) := Real.exp_le_exp.mpr (le_trans (hbound s) hkey)
    _ = Real.exp D * Real.exp (x ^ (1 + ε)) := Real.exp_add D _

theorem order_at_most_one_of_r_log_r_proof :
    (∀ (f : ℂ → ℂ) (K C₀ : ℝ), 0 ≤ K →
      (∀ s : ℂ, Real.log (max 1 ‖f s‖) ≤ K * (1 + ‖s‖) * Real.log (2 + ‖s‖) + C₀) →
      OrderAtMostOne f) ∧
    (∀ (f : ℂ → ℂ) (c : ℂ), OrderAtMostOne f → OrderAtMostOne (fun s => f (s + c))) := by
  refine ⟨order_at_most_one_of_r_log_r_aux, ?_⟩
  intro f c hf ε hε
  set a : ℝ := ε / 2
  have ha : 0 < a := half_pos hε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hf a ha
  set M : ℝ := (2 : ℝ) ^ (1 + a)
  have hM_pos : 0 < M := by positivity
  set X₀ : ℝ := max (max 1 ‖c‖) (M ^ (1 / a))
  have hX₀_ge1 : 1 ≤ X₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX₀_gec : ‖c‖ ≤ X₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  set D : ℝ := (X₀ + ‖c‖) ^ (1 + a)
  refine ⟨C₁ * Real.exp D, mul_pos hC₁_pos (Real.exp_pos D), ?_⟩
  intro s
  set x : ℝ := ‖s‖
  have hx : 0 ≤ x := norm_nonneg s
  have htri : ‖s + c‖ ≤ x + ‖c‖ := norm_add_le s c
  have hexp_le : ‖s + c‖ ^ (1 + a) ≤ D + x ^ (1 + ε) := by
    by_cases hle : x ≤ X₀
    · have h1 : ‖s + c‖ ^ (1 + a) ≤ D :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by positivity)
      have h2 : 0 ≤ x ^ (1 + ε) := Real.rpow_nonneg hx _
      linarith
    · push Not at hle
      have hx_pos : 0 < x := by linarith
      have hxc : ‖c‖ ≤ x := le_of_lt (lt_of_le_of_lt hX₀_gec hle)
      have h1 : ‖s + c‖ ^ (1 + a) ≤ M * x ^ (1 + a) := by
        calc ‖s + c‖ ^ (1 + a) ≤ (2 * x) ^ (1 + a) :=
              Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by positivity)
          _ = M * x ^ (1 + a) := Real.mul_rpow (by positivity) hx
      have h2 : M ≤ x ^ a := by
        have hM_le : M ^ (1 / a) ≤ x := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hle)
        calc M = (M ^ (1 / a)) ^ a := by
              rw [← Real.rpow_mul (le_of_lt hM_pos), one_div_mul_cancel (ne_of_gt ha), Real.rpow_one]
          _ ≤ x ^ a := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hM_pos) _) hM_le (le_of_lt ha)
      have hsplit : x ^ (1 + ε) = x ^ a * x ^ (1 + a) := by
        rw [← Real.rpow_add hx_pos]
        congr 1
        dsimp [a]
        ring
      have h3 : M * x ^ (1 + a) ≤ x ^ (1 + ε) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx _)
      have hD_nn : 0 ≤ D := Real.rpow_nonneg (by positivity) _
      linarith
  calc ‖f (s + c)‖ ≤ C₁ * Real.exp (‖s + c‖ ^ (1 + a)) := hC₁ (s + c)
    _ ≤ C₁ * Real.exp (D + x ^ (1 + ε)) := by gcongr
    _ = (C₁ * Real.exp D) * Real.exp (x ^ (1 + ε)) := by rw [Real.exp_add]; ring

/-! ### Unconditional Mathlib Jensen–Poisson Quotient Order-One Theorem (§3.4) -/

section JensenPoisson

open scoped ComplexConjugate
open Complex Metric Real MeromorphicOn

private lemma posLog_apply (x : ℝ) : Real.posLog x = max 0 (Real.log x) := by
  simp [Real.posLog_def]

private lemma posLog_eq_log_max_one {x : ℝ} (hx : 0 ≤ x) :
    Real.posLog x = Real.log (max 1 x) := by
  rw [posLog_apply]
  by_cases h1 : x ≤ 1
  · rw [max_eq_left h1, Real.log_one, max_eq_left (Real.log_nonpos hx h1)]
  · push Not at h1
    rw [max_eq_right (le_of_lt h1), max_eq_right (Real.log_nonneg (le_of_lt h1))]

private lemma posLog_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Real.posLog (a / b) ≤ Real.posLog a + Real.posLog b - Real.log b := by
  rw [posLog_apply, posLog_apply, posLog_apply]
  have hbm : 0 ≤ max 0 (Real.log b) - Real.log b := sub_nonneg.mpr (le_max_right _ _)
  have ham : 0 ≤ max 0 (Real.log a) := le_max_left _ _
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_div, Real.log_zero, max_self]
    linarith
  · rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb)]
    apply max_le
    · linarith
    · have ha_le : Real.log a ≤ max 0 (Real.log a) := le_max_right _ _
      have hb_nn : 0 ≤ max 0 (Real.log b) := le_max_left _ _
      linarith

private lemma blaschke_norm_sq_eq (R : ℝ) (u' z' : ℂ) :
    ‖(R : ℂ) ^ 2 - conj u' * z'‖ ^ 2 - R ^ 2 * ‖z' - u'‖ ^ 2 =
      (R ^ 2 - ‖u'‖ ^ 2) * (R ^ 2 - ‖z'‖ ^ 2) := by
  have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [h1, h1, h1, h1, ← Complex.ofReal_pow]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma circleAverage_mono_codiscrete {f₁ f₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : R ≠ 0)
    (hf₁ : CircleIntegrable f₁ c R) (hf₂ : CircleIntegrable f₂ c R)
    (hle : ∀ᶠ z in codiscreteWithin (sphere c |R|), f₁ z ≤ f₂ z) :
    Real.circleAverage f₁ c R ≤ Real.circleAverage f₂ c R := by
  have hmin_eq : f₁ =ᶠ[codiscreteWithin (sphere c |R|)] fun z => min (f₁ z) (f₂ z) := by
    filter_upwards [hle] with z hz
    exact (min_eq_left hz).symm
  have hmin_int : CircleIntegrable (fun z => min (f₁ z) (f₂ z)) c R := by
    have hform : (fun z => min (f₁ z) (f₂ z)) =
        fun z => ((f₁ z + f₂ z) - ‖f₁ z - f₂ z‖) / 2 := by
      funext z
      rw [Real.norm_eq_abs, min_def_lt]
      split_ifs with h
      · rw [abs_of_neg (sub_neg.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h))]; ring
    rw [hform]
    have hnorm : CircleIntegrable (fun z => ‖f₁ z - f₂ z‖) c R := (hf₁.sub hf₂).norm
    exact (((hf₁.add hf₂).sub hnorm).div_const 2)
  rw [circleAverage_congr_codiscreteWithin hmin_eq hR]
  exact circleAverage_mono hmin_int hf₂ fun z _ => min_le_right (f₁ z) (f₂ z)

private lemma poisson_log_sub_ge {c s u : ℂ} {R : ℝ}
    (hR : 0 < R) (hs : s ∈ ball c R) (hu : u ∈ closedBall c R) (hsu : s ≠ u) :
    Real.log ‖s - u‖ ≤ Real.circleAverage (poissonKernel c s • fun z => Real.log ‖z - u‖) c R := by
  have hu_le : ‖u - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hu
  have hs_lt : ‖s - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hs
  rcases eq_or_lt_of_le hu_le with hu_eq | hu_lt
  · have hmem : u ∈ sphere c R := by simpa [mem_sphere, dist_eq_norm] using hu_eq
    have h1 := circleAverage_re_herglotzRieszKernel_mul_log (c := c) (w := s) (ρ := u) (R := R) hmem hs
    have hcongr : Real.circleAverage (poissonKernel c s • fun z => Real.log ‖z - u‖) c R =
        Real.circleAverage ((Complex.re ∘ herglotzRieszKernel c s) * fun z => Real.log ‖z - u‖) c R := by
      apply circleAverage_congr_sphere
      intro z _
      simp [poissonKernel_eq_re_herglotzRieszKernel]
    rw [hcongr, h1]
  · let h_u : ℂ → ℂ := fun z => ((R : ℂ) ^ 2 - conj (u - c) * (z - c)) / (R : ℂ)
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
    have h_u_an : AnalyticOnNhd ℂ h_u (closedBall c R) := by
      intro z _
      have hlin : AnalyticAt ℂ (fun w : ℂ => (R : ℂ) ^ 2 - conj (u - c) * (w - c)) z :=
        analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
      exact hlin.div analyticAt_const hR_ne
    have h_u_ne : ∀ z ∈ closedBall c R, h_u z ≠ 0 := by
      intro z hz h0
      have hz_le : ‖z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hnum : (R : ℂ) ^ 2 - conj (u - c) * (z - c) = 0 := (div_eq_zero_iff.mp h0).resolve_right hR_ne
      have heq : conj (u - c) * (z - c) = (R : ℂ) ^ 2 := (sub_eq_zero.mp hnum).symm
      have hnorm : ‖conj (u - c) * (z - c)‖ < R ^ 2 := by
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [norm_nonneg (u - c), norm_nonneg (z - c)]
      rw [heq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR)] at hnorm
      exact lt_irrefl _ hnorm
    have h_harm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖h_u z‖) (closedBall c R) :=
      fun z hz => (h_u_an z hz).harmonicAt_log_norm (h_u_ne z hz)
    have h_pois := h_harm.circleAverage_poissonKernel_smul hs
    have h_sphere : Set.EqOn (poissonKernel c s • fun z => Real.log ‖z - u‖)
        (poissonKernel c s • fun z => Real.log ‖h_u z‖) (sphere c |R|) := by
      intro z hz
      rw [abs_of_pos hR, mem_sphere, dist_eq_norm] at hz
      change poissonKernel c s z * Real.log ‖z - u‖ = poissonKernel c s z * Real.log ‖h_u z‖
      congr 2
      have hsq := blaschke_norm_sq_eq R (u - c) (z - c)
      rw [hz, sub_self, mul_zero, sub_eq_zero] at hsq
      have hzu : (z - c) - (u - c) = z - u := by ring
      rw [hzu] at hsq
      have hnorm_hu : ‖h_u z‖ = ‖z - u‖ := by
        dsimp [h_u]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR)]
        have hsq2 : ‖(R : ℂ) ^ 2 - conj (u - c) * (z - c)‖ ^ 2 = (R * ‖z - u‖) ^ 2 := by
          linarith [mul_pow R ‖z - u‖ 2]
        have hpos1 : 0 ≤ ‖(R : ℂ) ^ 2 - conj (u - c) * (z - c)‖ := norm_nonneg _
        have hpos2 : 0 ≤ R * ‖z - u‖ := mul_nonneg (le_of_lt hR) (norm_nonneg _)
        have hlin : ‖(R : ℂ) ^ 2 - conj (u - c) * (z - c)‖ = R * ‖z - u‖ := by
          nlinarith
        rw [hlin, mul_div_cancel_left₀ _ (ne_of_gt hR)]
      rw [hnorm_hu]
    rw [circleAverage_congr_sphere h_sphere, h_pois]
    apply Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hsu))
    have hsq := blaschke_norm_sq_eq R (u - c) (s - c)
    have hsu' : (s - c) - (u - c) = s - u := by ring
    rw [hsu'] at hsq
    have hprod_nn : 0 ≤ (R ^ 2 - ‖u - c‖ ^ 2) * (R ^ 2 - ‖s - c‖ ^ 2) := by
      apply mul_nonneg <;> nlinarith [norm_nonneg (u - c), norm_nonneg (s - c)]
    have hge : R ^ 2 * ‖s - u‖ ^ 2 ≤ ‖(R : ℂ) ^ 2 - conj (u - c) * (s - c)‖ ^ 2 := by linarith
    dsimp [h_u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR), le_div_iff₀ hR]
    have hpos1 : 0 ≤ ‖(R : ℂ) ^ 2 - conj (u - c) * (s - c)‖ := norm_nonneg _
    have hpos2 : 0 ≤ ‖s - u‖ * R := mul_nonneg (norm_nonneg _) (le_of_lt hR)
    nlinarith

private lemma poissonKernel_mul_log_sub_circleIntegrable {c s u : ℂ} {R : ℝ}
    (hR : 0 < R) (hs : s ∈ ball c R) :
    CircleIntegrable (poissonKernel c s • fun z => Real.log ‖z - u‖) c R := by
  have hlog : CircleIntegrable (fun z => Real.log ‖z - u‖) c R :=
    ((analyticOnNhd_id.sub analyticOnNhd_const).mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hcont : ContinuousOn (poissonKernel c s) (sphere c |R|) := by
    rw [abs_of_pos hR]
    intro z hz
    have hzs : z - c - (s - c) ≠ 0 := by
      have hz' : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
      have hs' : ‖s - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hs
      intro h0
      have heq : z - c = s - c := sub_eq_zero.mp h0
      rw [heq] at hz'
      linarith
    have hpk : poissonKernel c s = fun z => ((z - c + (s - c)) / (z - c - (s - c))).re := by
      funext z
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simp [herglotzRieszKernel_def]
    rw [hpk]
    refine ContinuousAt.continuousWithinAt ?_
    exact Complex.continuous_re.continuousAt.comp
      (((continuousAt_id.sub continuousAt_const).add continuousAt_const).div
        ((continuousAt_id.sub continuousAt_const).sub continuousAt_const) hzs)
  have hcomm : (poissonKernel c s • fun z => Real.log ‖z - u‖) =
      (fun z => Real.log ‖z - u‖) • poissonKernel c s := by
    funext z
    exact mul_comm _ _
  rw [hcomm]
  exact hlog.smul_continuousOn hcont

private lemma finite_compl_mem_codiscreteWithin {U Z : Set ℂ} (hZ : Z.Finite) :
    Zᶜ ∈ codiscreteWithin U := by
  rw [mem_codiscreteWithin]
  intro x _
  rw [Filter.disjoint_iff]
  have hopen : IsOpen (Z \ {x})ᶜ := (hZ.sdiff).isClosed.isOpen_compl
  have h1 : (Z \ {x})ᶜ ∩ {x}ᶜ ∈ 𝓝[≠] x :=
    Filter.inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds (by simp))) self_mem_nhdsWithin
  refine ⟨(Z \ {x})ᶜ ∩ {x}ᶜ, h1, U \ Zᶜ, Filter.mem_principal_self _, ?_⟩
  exact Set.disjoint_left.mpr fun y hy1 hy2 => hy1.1 ⟨by simpa using hy2.2, hy1.2⟩

private lemma jensen_poisson_quotient_bound_disk
    (Lambda A_num D_den : ℂ → ℂ)
    (hLam : Entire Lambda) (hD : Entire D_den)
    (hD2 : D_den 2 ≠ 0)
    (hquot : ∀ s : ℂ, D_den s ≠ 0 → Lambda s = A_num s / D_den s)
    (r : ℝ) (hr : 1 ≤ r) (M_A M_D : ℝ)
    (hMA : ∀ w : ℂ, ‖w - 2‖ = 2 * r → Real.log (max 1 ‖A_num w‖) ≤ M_A)
    (hMD : ∀ w : ℂ, ‖w - 2‖ = 2 * r → Real.log (max 1 ‖D_den w‖) ≤ M_D)
    (s : ℂ) (hs : ‖s - 2‖ ≤ r) :
    Real.log (max 1 ‖Lambda s‖) ≤ 3 * (M_A + M_D - Real.log ‖D_den 2‖) := by
  set c : ℂ := 2
  set R : ℝ := 2 * r
  have hR_pos : 0 < R := by positivity
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hR_abs : |R| = R := abs_of_pos hR_pos
  have hs_ball : s ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]
    dsimp [c, R]
    linarith
  have hD_an : AnalyticOnNhd ℂ D_den (closedBall c |R|) := fun z _ => hD.analyticAt z
  have hLam_an : AnalyticOnNhd ℂ Lambda (closedBall c |R|) := fun z _ => hLam.analyticAt z
  have hD_jensen : Real.log ‖D_den c‖ ≤ Real.circleAverage (fun w => Real.log ‖D_den w‖) c R := by
    rw [hD_an.circleAverage_log_norm hR_ne hD2]
    suffices hnn : 0 ≤ ∑ᶠ u, (divisor D_den (closedBall c |R|) u : ℝ) * Real.log (R * ‖c - u‖⁻¹) by
      linarith
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ closedBall c |R|
    · by_cases huc : u = c
      · simp [huc]
      · have hdiv_nn : (0 : ℝ) ≤ (divisor D_den (closedBall c |R|) u : ℝ) := by
          exact_mod_cast hD_an.divisor_nonneg u
        have hdist_pos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huc))
        have hdist_le : ‖c - u‖ ≤ R := by
          simpa [mem_closedBall, dist_eq_norm, norm_sub_rev, hR_abs] using hu
        have hlog_nn : 0 ≤ Real.log (R * ‖c - u‖⁻¹) := by
          apply Real.log_nonneg
          rw [← div_eq_mul_inv, one_le_div hdist_pos]
          exact hdist_le
        exact mul_nonneg hdiv_nn hlog_nn
    · have h0 : divisor D_den (closedBall c |R|) u = 0 := by
        by_contra hne
        exact hu ((divisor D_den (closedBall c |R|)).supportWithinDomain hne)
      simp [h0]
  have hD_int : CircleIntegrable (fun w => Real.log ‖D_den w‖) c R :=
    (hD_an.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hLam_posLog_int : CircleIntegrable (fun w => Real.posLog ‖Lambda w‖) c R := by
    apply ContinuousOn.circleIntegrable'
    exact (Real.continuous_posLog.comp hLam.continuous.norm).continuousOn
  have hmean_le :
      Real.circleAverage (fun w => Real.posLog ‖Lambda w‖) c R ≤ M_A + M_D - Real.log ‖D_den c‖ := by
    have hD_not_top : ∀ u ∈ closedBall c |R|, meromorphicOrderAt D_den u ≠ ⊤ := by
      intro u hu
      have hconn : IsPreconnected (closedBall c |R|) := (convex_closedBall c |R|).isPreconnected
      have hc_mem : c ∈ closedBall c |R| := by simp
      have hc_ne : meromorphicOrderAt D_den c ≠ ⊤ := by
        rw [(hD_an c hc_mem).meromorphicOrderAt_eq]
        simp [(hD_an c hc_mem).analyticOrderAt_eq_zero.mpr hD2]
      exact (hD_an.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨c, hc_mem⟩, hconn⟩).mp
        ⟨⟨c, hc_mem⟩, hc_ne⟩ ⟨u, hu⟩
    have hZ_fin : (divisor D_den (closedBall c |R|)).support.Finite :=
      (divisor D_den (closedBall c |R|)).finiteSupport (isCompact_closedBall c |R|)
    have hD_nz_codisc : ∀ᶠ w in codiscreteWithin (sphere c |R|), D_den w ≠ 0 := by
      have hmem : (divisor D_den (closedBall c |R|)).supportᶜ ∈ codiscreteWithin (sphere c |R|) :=
        finite_compl_mem_codiscreteWithin hZ_fin
      filter_upwards [hmem, self_mem_codiscreteWithin (sphere c |R|)] with w hw_not hw_sph
      intro h0
      apply hw_not
      have hw_cb : w ∈ closedBall c |R| := sphere_subset_closedBall hw_sph
      rw [Function.mem_support, hD_an.divisor_apply hw_cb]
      have hne0 : analyticOrderAt D_den w ≠ 0 := (hD_an w hw_cb).analyticOrderAt_ne_zero.mpr h0
      have hne_top : analyticOrderAt D_den w ≠ ⊤ := by
        intro htop
        apply hD_not_top w hw_cb
        rw [(hD_an w hw_cb).meromorphicOrderAt_eq, htop]
        rfl
      cases hord : analyticOrderAt D_den w with
      | top => exact absurd hord hne_top
      | coe k =>
        rw [hord] at hne0
        have hk : k ≠ 0 := by exact_mod_cast hne0
        simpa using hk
    have hpw : ∀ᶠ w in codiscreteWithin (sphere c |R|),
        Real.posLog ‖Lambda w‖ ≤ (M_A + M_D) - Real.log ‖D_den w‖ := by
      filter_upwards [hD_nz_codisc, self_mem_codiscreteWithin (sphere c |R|)] with w hDw hw_sph
      have hw_norm : ‖w - 2‖ = 2 * r := by
        simpa [c, R, hR_abs, mem_sphere, dist_eq_norm] using hw_sph
      rw [hquot w hDw, norm_div]
      have hdiv := posLog_div_le (norm_nonneg (A_num w)) (norm_pos_iff.mpr hDw)
      have hA_le : Real.posLog ‖A_num w‖ ≤ M_A := by
        rw [posLog_eq_log_max_one (norm_nonneg _)]; exact hMA w hw_norm
      have hD_le : Real.posLog ‖D_den w‖ ≤ M_D := by
        rw [posLog_eq_log_max_one (norm_nonneg _)]; exact hMD w hw_norm
      linarith
    have hrhs_int : CircleIntegrable (fun w => (M_A + M_D) - Real.log ‖D_den w‖) c R :=
      (circleIntegrable_const (M_A + M_D) c R).sub hD_int
    calc Real.circleAverage (fun w => Real.posLog ‖Lambda w‖) c R
        ≤ Real.circleAverage (fun w => (M_A + M_D) - Real.log ‖D_den w‖) c R :=
          circleAverage_mono_codiscrete hR_ne hLam_posLog_int hrhs_int hpw
      _ = (M_A + M_D) - Real.circleAverage (fun w => Real.log ‖D_den w‖) c R := by
          have hsub : (fun w : ℂ => (M_A + M_D) - Real.log ‖D_den w‖) =
              (fun _ : ℂ => M_A + M_D) - (fun w : ℂ => Real.log ‖D_den w‖) := rfl
          rw [hsub, circleAverage_sub (circleIntegrable_const _ _ _) hD_int, circleAverage_const]
      _ ≤ M_A + M_D - Real.log ‖D_den c‖ := by linarith
  rw [← posLog_eq_log_max_one (norm_nonneg (Lambda s))]
  suffices hstep3 :
      Real.posLog ‖Lambda s‖ ≤ 3 * Real.circleAverage (fun w => Real.posLog ‖Lambda w‖) c R by
    linarith
  by_cases h1 : ‖Lambda s‖ ≤ 1
  · rw [posLog_apply, max_eq_left (Real.log_nonpos (norm_nonneg _) h1)]
    have hnn : 0 ≤ Real.circleAverage (fun w => Real.posLog ‖Lambda w‖) c R := by
      have h0 := circleAverage_mono (circleIntegrable_const 0 c R) hLam_posLog_int
        fun w _ => Real.posLog_nonneg
      simpa [circleAverage_const] using h0
    linarith
  · push Not at h1
    have hLam_s_ne : Lambda s ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [posLog_apply, max_eq_right (Real.log_nonneg (le_of_lt h1))]
    have hLam_not_top : ∀ u ∈ closedBall c |R|, meromorphicOrderAt Lambda u ≠ ⊤ := by
      intro u hu
      have hconn : IsPreconnected (closedBall c |R|) := (convex_closedBall c |R|).isPreconnected
      have hs_cb : s ∈ closedBall c |R| := by
        rw [hR_abs]; exact ball_subset_closedBall hs_ball
      have hs_ne : meromorphicOrderAt Lambda s ≠ ⊤ := by
        rw [(hLam_an s hs_cb).meromorphicOrderAt_eq]
        simp [(hLam_an s hs_cb).analyticOrderAt_eq_zero.mpr hLam_s_ne]
      exact (hLam_an.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨s, hs_cb⟩, hconn⟩).mp
        ⟨⟨s, hs_cb⟩, hs_ne⟩ ⟨u, hu⟩
    have hS_fin : (divisor Lambda (closedBall c |R|)).support.Finite :=
      (divisor Lambda (closedBall c |R|)).finiteSupport (isCompact_closedBall c |R|)
    obtain ⟨g, hg_an, hg_ne, hfac⟩ :=
      hLam_an.meromorphicOn.extract_zeros_poles (fun u => hLam_not_top u.1 u.2) hS_fin
    let S := hS_fin.toFinset
    let deg : ℂ → ℕ := fun u => (divisor Lambda (closedBall c |R|) u).toNat
    have hdeg_cast : ∀ u, (deg u : ℤ) = divisor Lambda (closedBall c |R|) u := fun u =>
      Int.toNat_of_nonneg (hLam_an.divisor_nonneg u)
    let F : ℂ → ℂ := fun z => (∏ u ∈ S, (z - u) ^ (deg u)) * g z
    have hcodisc : Lambda =ᶠ[codiscreteWithin (closedBall c |R|)] F := by
      filter_upwards [hfac] with z hz
      rw [hz]
      dsimp [F]
      change (∏ᶠ u : ℂ, (fun x : ℂ => x - u) ^ (divisor Lambda (closedBall c |R|) u)) z * g z =
        (∏ u ∈ S, (z - u) ^ (deg u)) * g z
      congr 1
      have hsub : Function.mulSupport
          (fun u : ℂ => (fun x : ℂ => x - u) ^ (divisor Lambda (closedBall c |R|) u)) ⊆ (S : Set ℂ) := by
        intro u hu
        rw [Function.mem_mulSupport] at hu
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        intro h0
        exact hu (by simp [h0])
      rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ => ?_
      change ((z - u) ^ (divisor Lambda (closedBall c |R|) u)) = (z - u) ^ (deg u)
      rw [← hdeg_cast u, zpow_natCast]
    have hs_cb : s ∈ closedBall c |R| := by rw [hR_abs]; exact ball_subset_closedBall hs_ball
    have hF_s : Lambda s = F s := by
      have hnhds : 𝓝[≠] s ≤ codiscreteWithin (closedBall c |R|) := by
        intro t ht
        rw [mem_codiscreteWithin] at ht
        have hdisj : Disjoint (𝓝[≠] s) (𝓟 (closedBall c |R| \ t)) := ht s hs_cb
        rw [Filter.disjoint_iff] at hdisj
        rcases hdisj with ⟨A, hA, B, hB, hAB⟩
        have hball : ball c R ∈ 𝓝[≠] s := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hs_ball)
        refine Filter.mem_of_superset (Filter.inter_mem hA hball) ?_
        intro y hy
        by_contra hyt
        have hyB : y ∈ B := hB ⟨by rw [hR_abs]; exact ball_subset_closedBall hy.2, hyt⟩
        exact Set.disjoint_left.mp hAB hy.1 hyB
      have hev : Lambda =ᶠ[𝓝[≠] s] F := hcodisc.filter_mono hnhds
      have hF_cont : ContinuousAt F s := by
        have h1 : Continuous (fun z : ℂ => ∏ u ∈ S, (z - u) ^ (deg u)) :=
          continuous_finsetProd S fun u _ => (continuous_id.sub continuous_const).pow (deg u)
        exact h1.continuousAt.mul (hg_an s hs_cb).continuousAt
      have ht1 : Tendsto Lambda (𝓝[≠] s) (𝓝 (Lambda s)) :=
        hLam.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto F (𝓝[≠] s) (𝓝 (F s)) :=
        hF_cont.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    have hs_not_S : ∀ u ∈ S, s ≠ u := by
      intro u hu heq
      subst heq
      apply hLam_s_ne
      rw [hF_s]
      dsimp [F]
      have hdeg_pos : 0 < deg s := by
        have hmem : divisor Lambda (closedBall c |R|) s ≠ 0 := by
          simpa [S, Set.Finite.mem_toFinset, Function.mem_support] using hu
        have hnn : 0 ≤ divisor Lambda (closedBall c |R|) s := hLam_an.divisor_nonneg s
        dsimp [deg]
        omega
      have hprod0 : (∏ u ∈ S, (s - u) ^ (deg u)) = 0 :=
        Finset.prod_eq_zero hu (by rw [sub_self, zero_pow (Nat.ne_of_gt hdeg_pos)])
      rw [hprod0, zero_mul]
    have hlog_s : Real.log ‖Lambda s‖ =
        (∑ u ∈ S, (deg u : ℝ) * Real.log ‖s - u‖) + Real.log ‖g s‖ := by
      rw [hF_s]
      dsimp [F]
      have hprod_ne : (∏ u ∈ S, (s - u) ^ (deg u)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ (sub_ne_zero.mpr (hs_not_S u hu))
      have hg_s_ne : g s ≠ 0 := hg_ne ⟨s, hs_cb⟩
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hprod_ne) (norm_ne_zero_iff.mpr hg_s_ne),
        norm_prod, Real.log_prod (fun u hu => norm_ne_zero_iff.mpr (pow_ne_zero _ (sub_ne_zero.mpr (hs_not_S u hu))))]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [norm_pow, Real.log_pow]
    have hg_harm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖g z‖) (closedBall c R) :=
      fun z hz => (hg_an z (by rwa [hR_abs])).harmonicAt_log_norm (hg_ne ⟨z, by rwa [hR_abs]⟩)
    have hg_pois : Real.log ‖g s‖ =
        Real.circleAverage (poissonKernel c s • fun z => Real.log ‖g z‖) c R :=
      (hg_harm.circleAverage_poissonKernel_smul hs_ball).symm
    have hg_int : CircleIntegrable (poissonKernel c s • fun z => Real.log ‖g z‖) c R := by
      have hlog : CircleIntegrable (fun z => Real.log ‖g z‖) c R :=
        ((hg_an.mono sphere_subset_closedBall).meromorphicOn).circleIntegrable_log_norm
      have hcont : ContinuousOn (poissonKernel c s) (sphere c |R|) := by
        rw [hR_abs]
        intro z hz
        have hzs : z - c - (s - c) ≠ 0 := by
          have hz' : ‖z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
          have hs' : ‖s - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hs_ball
          intro h0
          have heq : z - c = s - c := sub_eq_zero.mp h0
          rw [heq] at hz'
          linarith
        have hpk : poissonKernel c s = fun z => ((z - c + (s - c)) / (z - c - (s - c))).re := by
          funext z
          rw [poissonKernel_eq_re_herglotzRieszKernel]
          simp [herglotzRieszKernel_def]
        rw [hpk]
        exact (Complex.continuous_re.continuousAt.comp
          (((continuousAt_id.sub continuousAt_const).add continuousAt_const).div
            ((continuousAt_id.sub continuousAt_const).sub continuousAt_const) hzs)).continuousWithinAt
      have hcomm : (poissonKernel c s • fun z => Real.log ‖g z‖) =
          (fun z => Real.log ‖g z‖) • poissonKernel c s := by
        funext z; exact mul_comm _ _
      rw [hcomm]
      exact hlog.smul_continuousOn hcont
    have hsum_le :
        (∑ u ∈ S, (deg u : ℝ) * Real.log ‖s - u‖) + Real.log ‖g s‖ ≤
          Real.circleAverage
            (fun z => (∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) +
              poissonKernel c s z * Real.log ‖g z‖) c R := by
      have hterm_int : ∀ u ∈ S,
          CircleIntegrable (fun z => (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) c R := by
        intro u _
        exact (poissonKernel_mul_log_sub_circleIntegrable hR_pos hs_ball).const_mul (deg u : ℝ)
      have hsum_fn :
          (∑ u ∈ S, fun z : ℂ => (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) =
          (fun z : ℂ => ∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) := by
        funext z
        simp [Finset.sum_apply]
      have hsum_int : CircleIntegrable
          (fun z => ∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) c R := by
        rw [← hsum_fn]
        exact CircleIntegrable.sum S hterm_int
      have hadd_fn :
          (fun z => (∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) +
            poissonKernel c s z * Real.log ‖g z‖) =
          (fun z => ∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) +
            (poissonKernel c s • fun z => Real.log ‖g z‖) := rfl
      rw [hadd_fn, circleAverage_add hsum_int hg_int, ← hsum_fn, circleAverage_sum hterm_int, hg_pois]
      gcongr with u hu
      have hu_cb : u ∈ closedBall c R := by
        have hmem : u ∈ (divisor Lambda (closedBall c |R|)).support :=
          (Set.Finite.mem_toFinset hS_fin).mp hu
        have := (divisor Lambda (closedBall c |R|)).supportWithinDomain hmem
        rwa [hR_abs] at this
      have hge := poisson_log_sub_ge hR_pos hs_ball hu_cb (hs_not_S u hu)
      have hsmul : Real.circleAverage (fun z => (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) c R =
          (deg u : ℝ) * Real.circleAverage (poissonKernel c s • fun z => Real.log ‖z - u‖) c R := by
        simpa [Pi.smul_apply, smul_eq_mul] using
          circleAverage_fun_smul (c := c) (R := R) (a := (deg u : ℝ))
            (f := poissonKernel c s • fun z => Real.log ‖z - u‖)
      rw [hsmul]
      exact mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg _)
    have hpk_bounds : ∀ z ∈ sphere c |R|, 0 ≤ poissonKernel c s z ∧ poissonKernel c s z ≤ 3 := by
      intro z hz
      rw [hR_abs] at hz
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      simp only [Function.comp_apply, herglotzRieszKernel_def]
      have hlo := le_re_herglotzRieszKernel hz hs_ball
      have hhi := re_herglotzRieszKernel_le hz hs_ball
      have hs_le_r : ‖s - c‖ ≤ r := hs
      have hR_sub_pos : 0 < R - ‖s - c‖ := by dsimp [R]; linarith
      have hR_add_nn : 0 ≤ R + ‖s - c‖ := by linarith [norm_nonneg (s - c)]
      constructor
      · exact le_trans (div_nonneg (le_of_lt hR_sub_pos) hR_add_nn) hlo
      · refine le_trans hhi ?_
        rw [div_le_iff₀ hR_sub_pos]
        dsimp [R]
        linarith
    have hfinal_codisc : ∀ᶠ z in codiscreteWithin (sphere c |R|),
        (∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) +
          poissonKernel c s z * Real.log ‖g z‖ ≤
        3 * Real.posLog ‖Lambda z‖ := by
      have hnotS : (S : Set ℂ)ᶜ ∈ codiscreteWithin (sphere c |R|) :=
        finite_compl_mem_codiscreteWithin S.finite_toSet
      filter_upwards [Filter.codiscreteWithin_mono sphere_subset_closedBall hcodisc, hnotS,
        self_mem_codiscreteWithin (sphere c |R|)] with z hz_eq hz_notS hz_sph
      have hz_cb : z ∈ closedBall c |R| := sphere_subset_closedBall hz_sph
      have hzn : ∀ u ∈ S, z ≠ u := fun u hu heq => hz_notS (by simpa [heq] using hu)
      have hprod_ne : (∏ u ∈ S, (z - u) ^ (deg u)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ (sub_ne_zero.mpr (hzn u hu))
      have hg_z_ne : g z ≠ 0 := hg_ne ⟨z, hz_cb⟩
      have hlog_z : (∑ u ∈ S, (deg u : ℝ) * Real.log ‖z - u‖) + Real.log ‖g z‖ =
          Real.log ‖Lambda z‖ := by
        rw [hz_eq]
        dsimp [F]
        rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hprod_ne) (norm_ne_zero_iff.mpr hg_z_ne),
          norm_prod, Real.log_prod (fun u hu => norm_ne_zero_iff.mpr (pow_ne_zero _ (sub_ne_zero.mpr (hzn u hu))))]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [norm_pow, Real.log_pow]
      have hlhs : (∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) +
          poissonKernel c s z * Real.log ‖g z‖ =
          poissonKernel c s z * Real.log ‖Lambda z‖ := by
        rw [← hlog_z, mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hlhs]
      obtain ⟨hpk0, hpk3⟩ := hpk_bounds z hz_sph
      calc poissonKernel c s z * Real.log ‖Lambda z‖
          ≤ poissonKernel c s z * Real.posLog ‖Lambda z‖ :=
            mul_le_mul_of_nonneg_left (by rw [posLog_apply]; exact le_max_right _ _) hpk0
        _ ≤ 3 * Real.posLog ‖Lambda z‖ :=
            mul_le_mul_of_nonneg_right hpk3 Real.posLog_nonneg
    have hterm_int : ∀ u ∈ S,
        CircleIntegrable (fun z => (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) c R :=
      fun u _ => (poissonKernel_mul_log_sub_circleIntegrable hR_pos hs_ball).const_mul (deg u : ℝ)
    have hsum_fn' :
        (∑ u ∈ S, fun z : ℂ => (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) =
        (fun z : ℂ => ∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) := by
      funext z
      simp [Finset.sum_apply]
    have hlhs_int : CircleIntegrable
        (fun z => (∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) +
          poissonKernel c s z * Real.log ‖g z‖) c R := by
      have h1 : CircleIntegrable
          (fun z => ∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) c R := by
        rw [← hsum_fn']
        exact CircleIntegrable.sum S hterm_int
      exact h1.add hg_int
    have hrhs_int : CircleIntegrable (fun z => 3 * Real.posLog ‖Lambda z‖) c R :=
      hLam_posLog_int.const_mul 3
    calc Real.log ‖Lambda s‖
        = (∑ u ∈ S, (deg u : ℝ) * Real.log ‖s - u‖) + Real.log ‖g s‖ := hlog_s
      _ ≤ Real.circleAverage
            (fun z => (∑ u ∈ S, (deg u : ℝ) * (poissonKernel c s z * Real.log ‖z - u‖)) +
              poissonKernel c s z * Real.log ‖g z‖) c R := hsum_le
      _ ≤ Real.circleAverage (fun z => 3 * Real.posLog ‖Lambda z‖) c R :=
            circleAverage_mono_codiscrete hR_ne hlhs_int hrhs_int hfinal_codisc
      _ = 3 * Real.circleAverage (fun z => Real.posLog ‖Lambda z‖) c R := by
            simpa [smul_eq_mul] using
              circleAverage_fun_smul (c := c) (R := R) (a := (3 : ℝ))
                (f := fun z => Real.posLog ‖Lambda z‖)

end JensenPoisson

theorem jensen_poisson_quotient_order_one_proof
    (Lambda A_num D_den : ℂ → ℂ) (C_theta : ℝ)
    (hL_ent : Entire Lambda)
    (hD_ent : Entire D_den)
    (hD2 : D_den 2 ≠ 0)
    (hquot : ∀ s : ℂ, D_den s ≠ 0 → Lambda s = A_num s / D_den s)
    (hC : 0 ≤ C_theta)
    (hA_grow : ∀ s : ℂ, Real.log (max 1 ‖A_num s‖) ≤ C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖))
    (hD_grow : ∀ s : ℂ, Real.log (max 1 ‖D_den s‖) ≤ C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖)) :
    OrderAtMostOne Lambda := by
  apply order_at_most_one_of_r_log_r_proof.1 Lambda (216 * C_theta) (-3 * Real.log ‖D_den 2‖) (by positivity)
  intro s
  set r : ℝ := max 1 ‖s - 2‖
  have hr : 1 ≤ r := le_max_left _ _
  have hs_le : ‖s - 2‖ ≤ r := le_max_right _ _
  have hr_ub : r ≤ 3 + ‖s‖ := by
    apply max_le
    · linarith [norm_nonneg s]
    · have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have := norm_sub_le s (2 : ℂ)
      linarith
  have hlog5 : Real.log 5 ≤ 3 * Real.log (2 + ‖s‖) := by
    have h58 : (5 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
    have h2s : (2 : ℝ) ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
    calc Real.log 5 ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by norm_num) h58
      _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Real.log (2 + ‖s‖) := by gcongr
  set M : ℝ := 36 * C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hbound_w : ∀ w : ℂ, ‖w - 2‖ = 2 * r →
      C_theta * (1 + ‖w‖) * Real.log (2 + ‖w‖) ≤ M := by
    intro w hw
    have hw_ub : ‖w‖ ≤ 2 * r + 2 := by
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have := norm_add_le (w - 2) (2 : ℂ)
      simp only [sub_add_cancel] at this
      linarith
    have h1w : 1 + ‖w‖ ≤ 9 * (1 + ‖s‖) := by linarith [norm_nonneg s]
    have h2w : 2 + ‖w‖ ≤ 5 * (2 + ‖s‖) := by linarith [norm_nonneg s]
    have hlog_w : Real.log (2 + ‖w‖) ≤ 4 * Real.log (2 + ‖s‖) := by
      calc Real.log (2 + ‖w‖) ≤ Real.log (5 * (2 + ‖s‖)) :=
            Real.log_le_log (by linarith [norm_nonneg w]) h2w
        _ = Real.log 5 + Real.log (2 + ‖s‖) :=
            Real.log_mul (by norm_num) (by linarith [norm_nonneg s])
        _ ≤ 4 * Real.log (2 + ‖s‖) := by linarith
    have hlog_nn : 0 ≤ Real.log (2 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
    calc C_theta * (1 + ‖w‖) * Real.log (2 + ‖w‖)
        ≤ C_theta * (9 * (1 + ‖s‖)) * Real.log (2 + ‖w‖) := by gcongr
      _ ≤ C_theta * (9 * (1 + ‖s‖)) * (4 * Real.log (2 + ‖s‖)) := by gcongr
      _ = M := by dsimp [M]; ring
  have hMA : ∀ w : ℂ, ‖w - 2‖ = 2 * r → Real.log (max 1 ‖A_num w‖) ≤ M := fun w hw =>
    le_trans (hA_grow w) (hbound_w w hw)
  have hMD : ∀ w : ℂ, ‖w - 2‖ = 2 * r → Real.log (max 1 ‖D_den w‖) ≤ M := fun w hw =>
    le_trans (hD_grow w) (hbound_w w hw)
  have hjp := jensen_poisson_quotient_bound_disk Lambda A_num D_den hL_ent hD_ent hD2
    hquot r hr M M hMA hMD s hs_le
  have heq : 3 * (M + M - Real.log ‖D_den 2‖) =
      216 * C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖) + -3 * Real.log ‖D_den 2‖ := by
    dsimp [M]; ring
  linarith

end GrhAlgebraicWeil
