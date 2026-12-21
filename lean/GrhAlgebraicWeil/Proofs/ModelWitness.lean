-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrhAlgebraicWeil.Defs.Basic
public import GrhAlgebraicWeil.Defs.Inputs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace GrhAlgebraicWeil

open scoped Topology ENNReal BigOperators Matrix
open Filter MeasureTheory

/-! ## Linked Joint Consistency / Non-Vacuity Model Witness -/

/-- Native meromorphic Dedekind zeta model `(s * (1 - s))⁻¹` with NO value hack at `{0, 1}`. -/
private noncomputable def witnessZeta (s : ℂ) : ℂ :=
  (s * (1 - s))⁻¹

private lemma witnessZeta_dedekind : DedekindERHInput witnessZeta where
  endpoint_poles := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs0 hs1
      have hne : s * (1 - s) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr (Ne.symm hs1))
      exact (differentiableAt_id.mul ((differentiableAt_const 1).sub differentiableAt_id)).inv hne
    · refine ⟨fun s => (1 - s)⁻¹, ?_, by norm_num, ?_, by intro h; omega⟩
      · have hdiff : DifferentiableOn ℂ (fun s : ℂ => (1 - s)⁻¹) {s : ℂ | s ≠ 1} := by
          intro s hs
          exact (((differentiableAt_const 1).sub differentiableAt_id).inv
            (sub_ne_zero.mpr (Ne.symm hs))).differentiableWithinAt
        exact hdiff.analyticAt (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1))
      · filter_upwards [self_mem_nhdsWithin] with s _
        simp only [witnessZeta, sub_zero, Nat.cast_one, zpow_neg_one]
        rw [mul_inv_rev, mul_comm]
    · refine ⟨fun s => (-s)⁻¹, ?_, by norm_num, ?_, by intro h; omega⟩
      · have hdiff : DifferentiableOn ℂ (fun s : ℂ => (-s)⁻¹) {s : ℂ | s ≠ 0} := by
          intro s hs
          exact (differentiableAt_id.neg.inv (neg_ne_zero.mpr hs)).differentiableWithinAt
        exact hdiff.analyticAt (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0))
      · filter_upwards [self_mem_nhdsWithin] with s _
        simp only [witnessZeta, Nat.cast_one, zpow_neg_one]
        have hneg : s * (1 - s) = (s - 1) * (-s) := by ring
        rw [hneg, mul_inv_rev, mul_comm]
  nonvanishing_off_line := by
    intro s _ hs0 hs1
    exact inv_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr (Ne.symm hs1)))

private def witnessZeroRep : MatrixRep Unit 0 where
  toFun :=
    { toFun := fun _ => 1
      map_one' := rfl
      map_mul' := fun _ _ => by simp }

private lemma witnessZeroRep_noInv : HasNoInvariants witnessZeroRep.dual := by
  intro v _
  funext i
  exact Fin.elim0 i

private noncomputable def witnessCor23 :
    GoelRMCor23Input ((witnessZeroRep.dual.comp (MonoidHom.id Unit)).twist 1) Unit
      (fun _ => True) (fun _ => ()) (fun _ => 1) where
  placeNorm := fun _ => 2
  placeNorm_ge_two := fun _ _ => le_rfl
  finite_places_below := fun X => by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsub : {p : Unit × ℕ+ | True ∧ ((p.2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) < X} ⊆
        Set.univ ×ˢ {k : ℕ+ | (k : ℕ) < Nat.ceil (max 0 X / Real.log 2) + 1} := by
      rintro ⟨u, k⟩ ⟨_, hk⟩
      refine ⟨trivial, ?_⟩
      simp only [Nat.cast_ofNat] at hk
      have hdiv : ((k : ℕ) : ℝ) < max 0 X / Real.log 2 := by
        rw [lt_div_iff₀ hlog2]
        exact lt_of_lt_of_le hk (le_max_right 0 X)
      have hceil : max 0 X / Real.log 2 ≤ (Nat.ceil (max 0 X / Real.log 2) : ℝ) :=
        Nat.le_ceil _
      have hlt : ((k : ℕ) : ℝ) < ((Nat.ceil (max 0 X / Real.log 2) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hlt
    refine Set.Finite.subset ?_ hsub
    refine Set.Finite.prod Set.finite_univ ?_
    have hfinN : {n : ℕ | n < Nat.ceil (max 0 X / Real.log 2) + 1}.Finite :=
      Set.finite_lt_nat _
    exact hfinN.preimage (fun a _ b _ h => Subtype.ext h)
  traceCoeff := fun _ _ => 0
  traceCoeff_eq := fun _ _ _ => by simp [Matrix.trace]
  euler_log_deriv_hasSum := fun _ _ => by
    simp only [mul_zero, zero_mul, deriv_const, zero_div, neg_zero]
    exact hasSum_zero
  C_T := 0
  C_T_nonneg := le_rfl
  B_holo := fun _ _ _ => differentiableAt_const 1
  B_ne_zero := fun _ _ _ => one_ne_zero
  weighted_sum_bound := fun _ _ _ => by simp
  re_P_bound_ge_one := fun _ _ _ _ => by
    unfold smoothedPrimeSum
    simp

private noncomputable def witnessAbel :
    AbelLaplaceBridgeInput (fun _ : Unit => True) witnessCor23.placeNorm
      witnessCor23.traceCoeff (fun _ => 1) witnessCor23.C_T where
  C_init := 0
  C_init_nonneg := le_rfl
  re_P_bound_lt_one := fun _ _ _ _ _ => by
    unfold smoothedPrimeSum
    simp [witnessCor23]
  integrable_exp_P := fun _ _ _ _ => by
    unfold smoothedPrimeSum
    simp [witnessCor23]
  laplace_holo := fun _ _ => by
    unfold smoothedPrimeSum
    simp only [witnessCor23, mul_zero, zero_mul, tsum_zero, integral_zero]
    exact (differentiable_const (0 : ℂ)).differentiableOn
  abel_laplace_half_plane := fun _ _ _ _ => by
    unfold smoothedPrimeSum
    simp [witnessCor23, deriv_const]

private def witnessOmitted : OmittedLocalFactors where
  nFin := 0
  qFin := Fin.elim0
  qFin_gt_one := fun i => Fin.elim0 i
  dimFin := Fin.elim0
  eigFin := fun i => Fin.elim0 i
  eigFin_unitary := fun i => Fin.elim0 i
  nReal := 0
  deltaReal := Fin.elim0
  deltaReal_valid := fun i => Fin.elim0 i
  nComplex := 0
  mComplex := Fin.elim0
  expUnit := fun _ => 1
  expUnit_entire := differentiable_const 1
  expUnit_ne_zero := fun _ => one_ne_zero

private noncomputable def witnessIrred :
    IrreducibleConstituentInput Unit Unit Unit 0 where
  label := MonoidHom.id Unit
  ρ := witnessZeroRep
  lam := { toFun := 1, norm_eq_one := fun _ => by simp }
  ρ_dual := witnessZeroRep
  lam_dual := { toFun := 1, norm_eq_one := fun _ => by simp }
  retainedPlace := fun _ => True
  h_v := fun _ => ()
  frobArith := fun _ => ()
  psi := fun _ => 1
  psi_dual := fun _ => 1
  return_label_conj := fun _ _ => ⟨(), rfl⟩
  return_char_match := fun _ _ => rfl
  return_char_match_dual := fun _ _ => rfl
  inv_hyp := InvariantVanishingHypothesis.finitePsi rfl (fun _ _ => rfl)
    Function.surjective_id witnessZeroRep_noInv
  inv_hyp_dual := InvariantVanishingHypothesis.finitePsi rfl (fun _ _ => rfl)
    Function.surjective_id witnessZeroRep_noInv
  Lambda := fun _ => 1
  Lambda_dual := fun _ => 1
  eps := fun _ => 1
  omittedFactors := witnessOmitted
  omittedFactors_dual := witnessOmitted
  B := fun _ => 1
  B_dual := fun _ => 1
  meromorphic := fun _ => ⟨0, fun _ => 1, analyticAt_const, one_ne_zero,
    Filter.Eventually.of_forall (fun _ => by simp), fun _ => by simp⟩
  meromorphic_dual := fun _ => ⟨0, fun _ => 1, analyticAt_const, one_ne_zero,
    Filter.Eventually.of_forall (fun _ => by simp), fun _ => by simp⟩
  factor_eq_gt_one := fun _ _ => by
    simp only [OmittedLocalFactors.eval, witnessOmitted]
    rw [Finset.prod_eq_one (fun i _ => Fin.elim0 i),
      Finset.prod_eq_one (fun i _ => Fin.elim0 i),
      Finset.prod_eq_one (fun i _ => Fin.elim0 i)]
    ring
  factor_eq_dual_gt_one := fun _ _ => by
    simp only [OmittedLocalFactors.eval, witnessOmitted]
    rw [Finset.prod_eq_one (fun i _ => Fin.elim0 i),
      Finset.prod_eq_one (fun i _ => Fin.elim0 i),
      Finset.prod_eq_one (fun i _ => Fin.elim0 i)]
    ring
  eps_entire := differentiable_const 1
  eps_ne_zero := fun _ => one_ne_zero
  func_eq := fun _ => by simp
  cor23 := witnessCor23
  cor23_dual := witnessCor23
  abel_bridge := witnessAbel
  A_num := fun _ => 1
  D_den := fun _ => 1
  D_entire := differentiable_const 1
  D_at_two_ne_zero := one_ne_zero
  quot_eq := fun _ _ => by simp
  C_theta := 0
  C_theta_nonneg := le_rfl
  A_growth := fun _ => by simp
  D_growth := fun _ => by simp

private noncomputable def witnessParam : PureSemisimpleParameterInput (Fin 1) where
  weight := 0
  e := 0
  H_K := fun _ => Unit
  instGroupH := fun _ => inferInstance
  Γ_K := fun _ => Unit
  instGroupΓ := fun _ => inferInstance
  Place := fun _ => Unit
  dim_rep := fun _ => 0
  constituents := fun _ => witnessIrred
  LambdaZeta := witnessZeta
  LambdaR := fun _ => 1
  product_eq := fun _ => by simp [witnessIrred]

/-- Every admitted shape takes values in `[0, 1]`. -/
private lemma admittedShape_le_one {G : Type*} {Aff : Set (G → ℝ)} {f : G → ℝ}
    (hf : AdmittedShape Aff f) (x : G) : 0 ≤ f x ∧ f x ≤ 1 := by
  cases hf with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | one => exact ⟨zero_le_one, le_rfl⟩
  | clipAffine _ r =>
    unfold clip
    exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

/-- For disjoint intervals `[S_k, S_k + δ)` of width `δ > 0`, at most `2` indices `k`
satisfy `S_k ∈ (a - δ, a + δ)`. -/
private lemma card_overlap_le_two {n : ℕ} {S : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hdisj : DisjointBands S δ) (a : ℝ) :
    (Finset.univ.filter (fun k : Fin n => a - δ < S k ∧ S k < a + δ)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h2 : 2 < (Finset.univ.filter (fun k : Fin n => a - δ < S k ∧ S k < a + δ)).card := hgt
  rw [Finset.two_lt_card] at h2
  rcases h2 with ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  have hsep : ∀ u v : Fin n, u ≠ v → S u + δ ≤ S v ∨ S v + δ ≤ S u := by
    intro u v huv
    have hd : Disjoint (Set.Ico (S u) (S u + δ)) (Set.Ico (S v) (S v + δ)) := hdisj huv
    rw [Set.disjoint_left] at hd
    by_cases hle : S u ≤ S v
    · left
      by_contra hlt
      push Not at hlt
      exact hd (⟨hle, hlt⟩ : S v ∈ Set.Ico (S u) (S u + δ)) ⟨le_rfl, by linarith⟩
    · right
      push Not at hle
      by_contra hlt
      push Not at hlt
      exact hd ⟨le_rfl, by linarith⟩ (⟨le_of_lt hle, hlt⟩ : S u ∈ Set.Ico (S v) (S v + δ))
  rcases hsep i j hij with d1 | d1 <;>
  rcases hsep i k hik with d2 | d2 <;>
  rcases hsep j k hjk with d3 | d3 <;>
  linarith

/-- Concrete single-prime correlation bound for our non-vacuity witness (`p = 2`, `δ ≤ log 2 / 2`):
`profileCorr ≤ 100 * ∑ i, ENNReal.ofReal (e^(S i) * (b i)^2)`. -/
private lemma witness_single_prime_corr_bound
    {n : ℕ} (S : Fin n → ℝ) (δ : ℝ) (b : Fin n → ℝ) (f : Fin n → Unit → ℝ)
    (hδ : 0 < δ) (hδ_max : δ ≤ Real.log 2 / 2)
    (hb : ∀ i, 0 < b i) (hf : ∀ i, AdmittedShape Set.univ (f i))
    (hdisj : DisjointBands S δ) :
    let Q : ℝ → Unit → ℝ := fun t h =>
      ∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => f i h) t
    ∑' j : ℕ+,
      ENNReal.ofReal (Real.log 2) *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
          (ENNReal.ofReal (Q t ()) *
            ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ())) ≤
      ∑ i : Fin n, ENNReal.ofReal (100 * (Real.exp (S i) * (b i) ^ 2)) := by
  intro Q
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  -- Pointwise upper bound on `Q t ()`
  have hQ_le : ∀ t : ℝ, ENNReal.ofReal (Q t ()) ≤
      ∑ i : Fin n, ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t := by
    intro t
    have h1 : Q t () ≤ ∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => (1 : ℝ)) t := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (le_of_lt (hb i))
      by_cases ht : t ∈ Set.Ico (S i) (S i + δ)
      · simp [Set.indicator_of_mem ht, (admittedShape_le_one (hf i) ()).2]
      · simp [Set.indicator_of_notMem ht]
    calc ENNReal.ofReal (Q t ())
        ≤ ENNReal.ofReal (∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => (1 : ℝ)) t) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ∑ i : Fin n, ENNReal.ofReal (b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => (1 : ℝ)) t) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i _
          apply mul_nonneg (le_of_lt (hb i))
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) t
      _ = ∑ i : Fin n, ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases ht : t ∈ Set.Ico (S i) (S i + δ)
          · simp [Set.indicator_of_mem ht]
          · simp [Set.indicator_of_notMem ht]
  -- Bound each `j : ℕ+` term by `ENNReal.ofReal (4 * (2 : ℝ)^(-(j:ℝ)/2)) * ∑ i, ENNReal.ofReal (e^(S i) * b_i^2)`
  have hterm_j : ∀ j : ℕ+,
      ENNReal.ofReal (Real.log 2) *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
          (ENNReal.ofReal (Q t ()) *
            ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ())) ≤
      ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
        ∑ i : Fin n, ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) := by
    intro j
    -- Bound the integrand by the double sum over `(i, k)`
    have hint_le :
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
          (ENNReal.ofReal (Q t ()) *
            ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ())) ≤
        ∑ i : Fin n, ∑ k : Fin n,
          ∫⁻ t : ℝ,
            ENNReal.ofReal (Real.exp t) *
              (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
              (ENNReal.ofReal (b k) *
                (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) := by
      have hpw : ∀ t : ℝ,
          ENNReal.ofReal (Real.exp t) *
            (ENNReal.ofReal (Q t ()) *
              ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ())) ≤
          ∑ i : Fin n, ∑ k : Fin n,
            ENNReal.ofReal (Real.exp t) *
              (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
              (ENNReal.ofReal (b k) *
                (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) := by
        intro t
        calc ENNReal.ofReal (Real.exp t) *
              (ENNReal.ofReal (Q t ()) *
                ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ()))
            ≤ ENNReal.ofReal (Real.exp t) *
                ((∑ i : Fin n, ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
                 (∑ k : Fin n, ENNReal.ofReal (b k) *
                   (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2))) := by
              gcongr
              · exact hQ_le t
              · exact hQ_le (t + ((j : ℕ) : ℝ) * Real.log 2)
          _ = ∑ i : Fin n, ∑ k : Fin n,
                ENNReal.ofReal (Real.exp t) *
                  (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
                  (ENNReal.ofReal (b k) *
                    (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
      calc ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
              (ENNReal.ofReal (Q t ()) *
                ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ()))
          ≤ ∫⁻ t : ℝ, ∑ i : Fin n, ∑ k : Fin n,
              ENNReal.ofReal (Real.exp t) *
                (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
                (ENNReal.ofReal (b k) *
                  (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) :=
            lintegral_mono hpw
        _ = ∑ i : Fin n, ∑ k : Fin n,
              ∫⁻ t : ℝ,
                ENNReal.ofReal (Real.exp t) *
                  (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
                  (ENNReal.ofReal (b k) *
                    (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) := by
            rw [lintegral_finsetSum]
            · apply Finset.sum_congr rfl
              intro i _
              rw [lintegral_finsetSum]
              intro k _
              have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp t)) :=
                ENNReal.measurable_ofReal.comp Real.measurable_exp
              have hm2 : Measurable (fun t : ℝ =>
                  ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator (1 : ℝ → ℝ≥0∞) t) :=
                measurable_const.mul (measurable_const.indicator measurableSet_Ico)
              have hm3 : Measurable (fun t : ℝ =>
                  ENNReal.ofReal (b k) *
                    (Set.Ico (S k) (S k + δ)).indicator (1 : ℝ → ℝ≥0∞) (t + ((j : ℕ) : ℝ) * Real.log 2)) :=
                measurable_const.mul ((measurable_const.indicator measurableSet_Ico).comp
                  (measurable_id.add measurable_const))
              exact (hm1.mul hm2).mul hm3
            · intro i _
              apply Finset.measurable_sum
              intro k _
              have hm1 : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp t)) :=
                ENNReal.measurable_ofReal.comp Real.measurable_exp
              have hm2 : Measurable (fun t : ℝ =>
                  ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator (1 : ℝ → ℝ≥0∞) t) :=
                measurable_const.mul (measurable_const.indicator measurableSet_Ico)
              have hm3 : Measurable (fun t : ℝ =>
                  ENNReal.ofReal (b k) *
                    (Set.Ico (S k) (S k + δ)).indicator (1 : ℝ → ℝ≥0∞) (t + ((j : ℕ) : ℝ) * Real.log 2)) :=
                measurable_const.mul ((measurable_const.indicator measurableSet_Ico).comp
                  (measurable_id.add measurable_const))
              exact (hm1.mul hm2).mul hm3
    -- Bound each `(i, k)` integral: zero unless `|S k - (S i + j log 2)| < δ`, otherwise
    -- `≤ ENNReal.ofReal (2 * (√2)⁻¹^j * (e^(S i) b_i^2 + e^(S k) b_k^2))`
    have hpair : ∀ i k : Fin n,
        ∫⁻ t : ℝ,
          ENNReal.ofReal (Real.exp t) *
            (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
            (ENNReal.ofReal (b k) *
              (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) ≤
        if (S i + ((j : ℕ) : ℝ) * Real.log 2 - δ < S k ∧
            S k < S i + ((j : ℕ) : ℝ) * Real.log 2 + δ) then
          ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
            (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
             ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2))
        else 0 := by
      intro i k
      by_cases hov : S i + ((j : ℕ) : ℝ) * Real.log 2 - δ < S k ∧
          S k < S i + ((j : ℕ) : ℝ) * Real.log 2 + δ
      · simp only [hov]
        have hsqrt_pow : Real.exp (-((j : ℕ) : ℝ) * Real.log 2 / 2) = (Real.sqrt 2)⁻¹ ^ (j : ℕ) := by
          have h1 : Real.exp (-((j : ℕ) : ℝ) * Real.log 2 / 2) =
              (Real.exp (-Real.log 2 / 2)) ^ (j : ℕ) := by
            rw [← Real.exp_nat_mul]
            congr 1; ring
          rw [h1]
          congr 1
          rw [show -Real.log 2 / 2 = -(Real.log 2 / 2) by ring, Real.exp_neg]
          congr 1
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        have hval_le : ∀ t ∈ Set.Ico (S i) (S i + δ),
            Real.exp t * b i * b k ≤
              2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ) *
                (Real.exp (S i) * (b i) ^ 2 + Real.exp (S k) * (b k) ^ 2) := by
          intro t ht
          have ht_le : t ≤ S i + δ := le_of_lt ht.2
          have hexp_t : Real.exp t ≤ Real.exp (S i + δ) := Real.exp_le_exp.mpr ht_le
          have h3d : Real.exp (3 * δ / 2) ≤ 2 := by
            calc Real.exp (3 * δ / 2) ≤ Real.exp (Real.log 2) := by
                  apply Real.exp_le_exp.mpr; linarith
              _ = 2 := Real.exp_log (by norm_num)
          have hdiff : S i ≤ (S i + S k) / 2 - ((j : ℕ) : ℝ) * Real.log 2 / 2 + δ / 2 := by
            linarith [hov.1]
          have hexp_split : Real.exp (S i + δ) ≤
              Real.exp (3 * δ / 2) * Real.exp (-((j : ℕ) : ℝ) * Real.log 2 / 2) *
                (Real.exp (S i / 2) * Real.exp (S k / 2)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            linarith
          have hamgm : (Real.exp (S i / 2) * b i) * (Real.exp (S k / 2) * b k) ≤
              Real.exp (S i) * (b i) ^ 2 + Real.exp (S k) * (b k) ^ 2 := by
            have hsq := sq_nonneg (Real.exp (S i / 2) * b i - Real.exp (S k / 2) * b k)
            have h1 : (Real.exp (S i / 2) * b i) ^ 2 = Real.exp (S i) * (b i) ^ 2 := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
            have h2 : (Real.exp (S k / 2) * b k) ^ 2 = Real.exp (S k) * (b k) ^ 2 := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
            nlinarith
          have hprod : Real.exp t * b i * b k ≤
              Real.exp (3 * δ / 2) * (Real.sqrt 2)⁻¹ ^ (j : ℕ) *
                ((Real.exp (S i / 2) * b i) * (Real.exp (S k / 2) * b k)) := by
            rw [← hsqrt_pow]
            have hbb : 0 ≤ b i * b k := mul_nonneg (le_of_lt (hb i)) (le_of_lt (hb k))
            calc Real.exp t * b i * b k
                = Real.exp t * (b i * b k) := by ring
              _ ≤ Real.exp (S i + δ) * (b i * b k) := mul_le_mul_of_nonneg_right hexp_t hbb
              _ ≤ (Real.exp (3 * δ / 2) * Real.exp (-((j : ℕ) : ℝ) * Real.log 2 / 2) *
                    (Real.exp (S i / 2) * Real.exp (S k / 2))) * (b i * b k) :=
                  mul_le_mul_of_nonneg_right hexp_split hbb
              _ = Real.exp (3 * δ / 2) * Real.exp (-((j : ℕ) : ℝ) * Real.log 2 / 2) *
                    ((Real.exp (S i / 2) * b i) * (Real.exp (S k / 2) * b k)) := by ring
          have hpos_f : 0 ≤ (Real.sqrt 2)⁻¹ ^ (j : ℕ) := by positivity
          have hpos_e : 0 ≤ Real.exp (3 * δ / 2) := Real.exp_nonneg _
          have hpos_m : 0 ≤ (Real.exp (S i / 2) * b i) * (Real.exp (S k / 2) * b k) :=
            mul_nonneg (mul_nonneg (Real.exp_nonneg _) (le_of_lt (hb i)))
              (mul_nonneg (Real.exp_nonneg _) (le_of_lt (hb k)))
          calc Real.exp t * b i * b k
              ≤ Real.exp (3 * δ / 2) * (Real.sqrt 2)⁻¹ ^ (j : ℕ) *
                  ((Real.exp (S i / 2) * b i) * (Real.exp (S k / 2) * b k)) := hprod
            _ ≤ 2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ) *
                  (Real.exp (S i) * (b i) ^ 2 + Real.exp (S k) * (b k) ^ 2) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_right h3d hpos_f
                · exact hamgm
                · exact hpos_m
                · positivity
        -- Integrate over `[S i, S i + δ)` of measure `δ ≤ 1`
        have hdom : ∀ t : ℝ,
            ENNReal.ofReal (Real.exp t) *
              (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
              (ENNReal.ofReal (b k) *
                (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) ≤
            (Set.Ico (S i) (S i + δ)).indicator
              (fun _ => ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
                (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
                 ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2))) t := by
          intro t
          by_cases ht : t ∈ Set.Ico (S i) (S i + δ)
          · simp only [Set.indicator_of_mem ht, Pi.one_apply, mul_one]
            have hind_le : (Set.Ico (S k) (S k + δ)).indicator (1 : ℝ → ℝ≥0∞)
                (t + ((j : ℕ) : ℝ) * Real.log 2) ≤ 1 := by
              by_cases htk : t + ((j : ℕ) : ℝ) * Real.log 2 ∈ Set.Ico (S k) (S k + δ)
              · simp [Set.indicator_of_mem htk]
              · simp [Set.indicator_of_notMem htk]
            calc ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (b i) *
                  (ENNReal.ofReal (b k) * (Set.Ico (S k) (S k + δ)).indicator 1
                    (t + ((j : ℕ) : ℝ) * Real.log 2))
                ≤ ENNReal.ofReal (Real.exp t) * ENNReal.ofReal (b i) * (ENNReal.ofReal (b k) * 1) := by
                  gcongr
              _ = ENNReal.ofReal (Real.exp t * b i * b k) := by
                  rw [mul_one, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
                    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (le_of_lt (hb i)))]
              _ ≤ ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ) *
                    (Real.exp (S i) * (b i) ^ 2 + Real.exp (S k) * (b k) ^ 2)) :=
                  ENNReal.ofReal_le_ofReal (hval_le t ht)
              _ = ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
                    (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
                     ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2)) := by
                  rw [ENNReal.ofReal_mul (by positivity),
                    ENNReal.ofReal_add (by positivity) (by positivity)]
          · simp [Set.indicator_of_notMem ht]
        calc ∫⁻ t : ℝ, _
            ≤ ∫⁻ t : ℝ, (Set.Ico (S i) (S i + δ)).indicator
                (fun _ => ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
                  (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
                   ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2))) t :=
              lintegral_mono hdom
          _ = ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
                (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
                 ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2)) *
                volume (Set.Ico (S i) (S i + δ)) := by
              rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, mul_comm]
          _ ≤ ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
                (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
                 ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2)) * 1 := by
              gcongr
              rw [Real.volume_Ico, add_sub_cancel_left]
              exact ENNReal.ofReal_le_one.mpr (by linarith)
          _ = _ := mul_one _
      · simp only [hov, ↓reduceIte]
        have hzero : ∀ t : ℝ,
            ENNReal.ofReal (Real.exp t) *
              (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
              (ENNReal.ofReal (b k) *
                (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) = 0 := by
          intro t
          by_cases ht1 : t ∈ Set.Ico (S i) (S i + δ)
          · by_cases ht2 : t + ((j : ℕ) : ℝ) * Real.log 2 ∈ Set.Ico (S k) (S k + δ)
            · exfalso
              exact hov ⟨by linarith [ht1.1, ht2.2], by linarith [ht1.2, ht2.1]⟩
            · simp [Set.indicator_of_notMem ht2]
          · simp [Set.indicator_of_notMem ht1]
        simp [hzero]
    -- Now sum `hpair i k` over `i, k : Fin n`, using `card_overlap_le_two` in both variables!
    have hsum_ik :
        ∑ i : Fin n, ∑ k : Fin n,
          (if (S i + ((j : ℕ) : ℝ) * Real.log 2 - δ < S k ∧
              S k < S i + ((j : ℕ) : ℝ) * Real.log 2 + δ) then
            ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
              (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
               ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2))
          else 0) ≤
        ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
          ∑ i : Fin n, ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) := by
      let P : Fin n → Fin n → Prop := fun i k =>
        S i + ((j : ℕ) : ℝ) * Real.log 2 - δ < S k ∧
        S k < S i + ((j : ℕ) : ℝ) * Real.log 2 + δ
      let c : ℝ≥0∞ := ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ))
      let w : Fin n → ℝ≥0∞ := fun i => ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2)
      have hsplit :
          ∑ i : Fin n, ∑ k : Fin n, (if P i k then c * (w i + w k) else 0) =
          (∑ i : Fin n, ∑ k : Fin n, if P i k then c * w i else 0) +
          (∑ i : Fin n, ∑ k : Fin n, if P i k then c * w k else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp [mul_add]
      have hpart1 : ∑ i : Fin n, ∑ k : Fin n, (if P i k then c * w i else 0) ≤
          2 * c * ∑ i : Fin n, w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun k : Fin n => P i k)).card ≤ 2 :=
          card_overlap_le_two hδ hdisj (S i + ((j : ℕ) : ℝ) * Real.log 2)
        have hcast : ((Finset.univ.filter (fun k : Fin n => P i k)).card : ℝ≥0∞) ≤ 2 := by
          exact_mod_cast hcard
        calc ((Finset.univ.filter (fun k : Fin n => P i k)).card : ℝ≥0∞) * (c * w i)
            ≤ 2 * (c * w i) := by gcongr
          _ = 2 * c * w i := by ring
      have hpart2 : ∑ i : Fin n, ∑ k : Fin n, (if P i k then c * w k else 0) ≤
          2 * c * ∑ k : Fin n, w k := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt_eq : Finset.univ.filter (fun i : Fin n => P i k) =
            Finset.univ.filter (fun i : Fin n =>
              (S k - ((j : ℕ) : ℝ) * Real.log 2) - δ < S i ∧
              S i < (S k - ((j : ℕ) : ℝ) * Real.log 2) + δ) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        rw [hfilt_eq]
        have hcard : (Finset.univ.filter (fun i : Fin n =>
            (S k - ((j : ℕ) : ℝ) * Real.log 2) - δ < S i ∧
            S i < (S k - ((j : ℕ) : ℝ) * Real.log 2) + δ)).card ≤ 2 :=
          card_overlap_le_two hδ hdisj (S k - ((j : ℕ) : ℝ) * Real.log 2)
        have hcast : ((Finset.univ.filter (fun i : Fin n =>
            (S k - ((j : ℕ) : ℝ) * Real.log 2) - δ < S i ∧
            S i < (S k - ((j : ℕ) : ℝ) * Real.log 2) + δ)).card : ℝ≥0∞) ≤ 2 := by
          exact_mod_cast hcard
        calc ((Finset.univ.filter _).card : ℝ≥0∞) * (c * w k)
            ≤ 2 * (c * w k) := by gcongr
          _ = 2 * c * w k := by ring
      have h4c : 2 * c * (∑ i : Fin n, w i) + 2 * c * (∑ i : Fin n, w i) =
          ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) * ∑ i : Fin n, w i := by
        have h8 : ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) = 4 * c := by
          dsimp [c]
          rw [show (8 : ℝ) * (Real.sqrt 2)⁻¹ ^ (j : ℕ) = 4 * (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) by ring,
            ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [h8]
        ring
      calc ∑ i : Fin n, ∑ k : Fin n, (if P i k then c * (w i + w k) else 0)
          = (∑ i : Fin n, ∑ k : Fin n, if P i k then c * w i else 0) +
            (∑ i : Fin n, ∑ k : Fin n, if P i k then c * w k else 0) := hsplit
        _ ≤ 2 * c * (∑ i : Fin n, w i) + 2 * c * (∑ i : Fin n, w i) := add_le_add hpart1 hpart2
        _ = ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) * ∑ i : Fin n, w i := h4c
    calc ENNReal.ofReal (Real.log 2) *
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
            (ENNReal.ofReal (Q t ()) *
              ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ()))
        ≤ 1 * ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
            (ENNReal.ofReal (Q t ()) *
              ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ())) := by
          gcongr
          exact ENNReal.ofReal_le_one.mpr hlog2_le_one
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
            (ENNReal.ofReal (Q t ()) *
              ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ())) := one_mul _
      _ ≤ ∑ i : Fin n, ∑ k : Fin n,
            ∫⁻ t : ℝ,
              ENNReal.ofReal (Real.exp t) *
                (ENNReal.ofReal (b i) * (Set.Ico (S i) (S i + δ)).indicator 1 t) *
                (ENNReal.ofReal (b k) *
                  (Set.Ico (S k) (S k + δ)).indicator 1 (t + ((j : ℕ) : ℝ) * Real.log 2)) := hint_le
      _ ≤ ∑ i : Fin n, ∑ k : Fin n,
            (if (S i + ((j : ℕ) : ℝ) * Real.log 2 - δ < S k ∧
                S k < S i + ((j : ℕ) : ℝ) * Real.log 2 + δ) then
              ENNReal.ofReal (2 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
                (ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) +
                 ENNReal.ofReal (Real.exp (S k) * (b k) ^ 2))
            else 0) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hpair i k))
      _ ≤ ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
            ∑ i : Fin n, ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) := hsum_ik
  -- Now sum over `j : ℕ+`: `∑' j : ℕ+, 8 * (√2)⁻¹^j ≤ 8 * ∑' k : ℕ, (√2)⁻¹^k = 8 / (1 - (√2)⁻¹) ≤ 100`!
  have hgeom : ∑' j : ℕ+, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) ≤ 100 := by
    have hlt1 : (Real.sqrt 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hle_nat : ∑' j : ℕ+, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) ≤
        ∑' k : ℕ, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ k) := by
      have hinj : Function.Injective (fun j : ℕ+ => (j : ℕ)) := Subtype.val_injective
      exact ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun k : ℕ => ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ k))
    have hsum_eq : ∑' k : ℕ, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ k) =
        ENNReal.ofReal 8 * (1 - ENNReal.ofReal (Real.sqrt 2)⁻¹)⁻¹ := by
      have h1 : ∀ k : ℕ, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ k) =
          ENNReal.ofReal 8 * (ENNReal.ofReal (Real.sqrt 2)⁻¹) ^ k := by
        intro k
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity)]
      simp_rw [h1]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hinv_le : (1 - ENNReal.ofReal (Real.sqrt 2)⁻¹)⁻¹ ≤ ENNReal.ofReal 4 := by
      have hsq2 : (Real.sqrt 2)⁻¹ ≤ (3 : ℝ) / 4 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hsub : ENNReal.ofReal (1 / 4 : ℝ) ≤ 1 - ENNReal.ofReal (Real.sqrt 2)⁻¹ := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc (1 - ENNReal.ofReal (Real.sqrt 2)⁻¹)⁻¹
          ≤ (ENNReal.ofReal (1 / 4 : ℝ))⁻¹ := ENNReal.inv_le_inv.mpr hsub
        _ = ENNReal.ofReal 4 := by
            rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
            norm_num
    calc ∑' j : ℕ+, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ))
        ≤ ∑' k : ℕ, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ k) := hle_nat
      _ = ENNReal.ofReal 8 * (1 - ENNReal.ofReal (Real.sqrt 2)⁻¹)⁻¹ := hsum_eq
      _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal 4 := by gcongr
      _ = ENNReal.ofReal 32 := by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ 100 := by
          rw [show (100 : ℝ≥0∞) = ENNReal.ofReal 100 by norm_num]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc ∑' j : ℕ+,
        ENNReal.ofReal (Real.log 2) *
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
            (ENNReal.ofReal (Q t ()) *
              ENNReal.ofReal (Q (t + ((j : ℕ) : ℝ) * Real.log 2) ()))
      ≤ ∑' j : ℕ+,
          ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ)) *
            ∑ i : Fin n, ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) :=
        ENNReal.tsum_le_tsum hterm_j
    _ = (∑' j : ℕ+, ENNReal.ofReal (8 * (Real.sqrt 2)⁻¹ ^ (j : ℕ))) *
          ∑ i : Fin n, ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) := ENNReal.tsum_mul_right
    _ ≤ 100 * ∑ i : Fin n, ENNReal.ofReal (Real.exp (S i) * (b i) ^ 2) := by gcongr
    _ = ∑ i : Fin n, ENNReal.ofReal (100 * (Real.exp (S i) * (b i) ^ 2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show (100 : ℝ≥0∞) = ENNReal.ofReal 100 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]

@[instance_reducible] private def witnessMU : MeasurableSpace Unit := ⊤

private def witnessSUnit : GroupSurjection Unit Unit where
  label := MonoidHom.id Unit
  surj := Function.surjective_id
  Γ_K := ⊤

private noncomputable def witnessMUnit :
    @GoelRMProp21Input Unit Unit _ _ _ witnessMU _ _ _ Unit Unit Unit witnessMU
      (@Measure.dirac Unit witnessMU ()) Unit :=
  letI : MeasurableSpace Unit := witnessMU
  { prob_ν := inferInstance
    surj := witnessSUnit
    continuous_label := continuous_id
    lam := fun _ =>
      { toFun := 1
        norm_eq_one := fun _ => by simp
        continuous_toFun := continuous_const }
    retainedPrime := fun _ => True
    cofinite_retained := by simp
    primeNorm := fun _ => 2
    primeNorm_ge_two := fun _ _ => le_rfl
    placeNorm := fun _ => 2
    frobArith := fun _ => 1
    psi := fun _ _ => 1
    h_p := fun _ _ => ()
    measurable_h_p := fun _ _ => measurable_const
    goodEvent := fun _ => Set.univ
    goodEvent_meas := fun _ _ => MeasurableSet.univ
    goodEvent_ae := fun _ _ => Filter.Eventually.of_forall (fun _ => trivial)
    supp_generates := by
      have hmem : (() : Unit) ∈ lawSupportUnion (Measure.dirac ()) (fun _ : Unit => True)
          (fun _ _ : Unit => ()) := by
        refine Set.mem_iUnion.mpr ⟨(), Set.mem_iUnion.mpr ⟨trivial, ?_⟩⟩
        intro U _ hU
        have hmap : (Measure.dirac ()).map (fun _ : Unit => ()) = Measure.dirac () := by
          have hid : (fun _ : Unit => ()) = id := funext (fun () => rfl)
          rw [hid, Measure.map_id]
        have hU_meas : @MeasurableSet Unit witnessMU U := trivial
        rw [hmap, Measure.dirac_apply' _ hU_meas, Set.indicator_of_mem hU]
        exact zero_lt_one
      have htop : (Subgroup.closure (lawSupportUnion (Measure.dirac ()) (fun _ : Unit => True)
          (fun _ _ : Unit => ())) : Set Unit) = Set.univ := by
        ext x
        cases x
        exact ⟨fun _ => trivial, fun _ => Subgroup.subset_closure hmem⟩
      rw [htop, closure_univ]
    cyclePlace := fun _ _ _ => ()
    cycleLen := fun _ _ _ => 1
    cycleLen_exact := fun _ _ t _ _ =>
      ⟨one_pos, QuotientGroup.induction_on t (fun _ => rfl), fun k hk1 hk2 => by omega⟩
    norm_match := fun _ _ _ _ _ => by simp
    label_conj_match := fun _ _ _ _ _ _ _ _ => ⟨1, rfl⟩
    eigenvalue_match := fun _ _ _ _ _ _ _ _ _ => rfl }

private def witnessLUnit : CosetLifts witnessMUnit.surj where
  lift := fun _ => ()
  label_mk := fun t => QuotientGroup.induction_on t (fun _ => rfl)

@[instance_reducible] private noncomputable def witnessFT : Fintype (CosetSpace witnessMUnit.surj.Γ_K) :=
  Fintype.ofFinite (CosetSpace witnessMUnit.surj.Γ_K)

@[instance_reducible] private noncomputable def witnessDE : DecidableEq (CosetSpace witnessMUnit.surj.Γ_K) :=
  Classical.decEq _

@[instance_reducible] private def witnessTopM :
    TopologicalSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := ⊤

@[instance_reducible] private def witnessTopDisc :
    TopologicalSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := ⊥

private lemma witnessT2M : @T2Space (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) witnessTopDisc := by
  let _ : TopologicalSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessTopDisc
  have : DiscreteTopology (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := ⟨rfl⟩
  infer_instance

@[instance_reducible] private def witnessMM : MeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := ⊤

private lemma witnessOMS :
    @OpensMeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) witnessTopDisc witnessMM :=
  @OpensMeasurableSpace.mk _ witnessTopDisc witnessMM (fun _ _ => trivial)

private noncomputable def witnessBIUnit :
    @GoelRMBandsInput Unit Unit _ _ _ witnessMU _ _ _ _ Unit Unit Unit witnessMU
      (@Measure.dirac Unit witnessMU ()) Unit _ witnessMUnit witnessFT witnessDE
      witnessTopDisc witnessT2M witnessMM witnessOMS
      witnessLUnit Set.univ :=
  letI : MeasurableSpace Unit := witnessMU
  letI : Fintype (CosetSpace witnessMUnit.surj.Γ_K) := witnessFT
  letI : DecidableEq (CosetSpace witnessMUnit.surj.Γ_K) := witnessDE
  letI : TopologicalSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessTopDisc
  letI : T2Space (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessT2M
  letI : MeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessMM
  letI : OpensMeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessOMS
  { μ_H := Measure.dirac ()
    prob_μ_H := inferInstance
    haar_right_inv := fun u => by
      have hf : (fun x : Unit => x * u) = id := funext (fun () => rfl)
      rw [hf, Measure.map_id]
    continuous_proj := continuous_of_discreteTopology
    measurable_proj := fun _ _ => trivial
    measurable_mul_H := fun _ => fun _ _ => trivial
    measurable_mul_G := fun _ => fun _ _ => trivial
    affH_const := fun _ => Set.mem_univ _
    affH_add := fun _ _ _ _ => Set.mem_univ _
    affH_smul := fun _ _ _ => Set.mem_univ _
    ambient_coord_re := fun _ _ _ => Set.mem_univ _
    ambient_coord_im := fun _ _ _ => Set.mem_univ _
    ambient_coord_reg := fun _ => Set.mem_univ _
    measurable_phase := fun _ _ => fun _ _ => trivial
    measurable_label_eq := fun _ => trivial
    measurable_eval_shift := fun _ _ _ _ _ => fun _ _ => trivial
    deltaMax := Real.log 2 / 2
    deltaMax_pos := by positivity
    costShort := fun S _ b _ => ENNReal.ofReal (100 * (Real.exp S * b ^ 2))
    cost_measurable := fun _ _ _ _ _ _ _ _ => measurable_const
    cost_affine_bound := fun _ _ B hB _ _ _ => by
      refine ⟨ENNReal.ofReal (100 * (2 * B)), ENNReal.ofReal_ne_top, fun S b hb => ?_⟩
      rw [setLIntegral_const, Real.volume_Icc]
      have hlen : B - -B = 2 * B := by ring
      rw [hlen]
      have h1 : ENNReal.ofReal (100 * (Real.exp S * b ^ 2)) * ENNReal.ofReal (2 * B) =
          ENNReal.ofReal (100 * (2 * B)) * ENNReal.ofReal (Real.exp S * b ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      exact h1.le
    cost_const_bound := fun _ _ _ => by
      refine ⟨ENNReal.ofReal 100, ENNReal.ofReal_ne_top, fun S b _ => ?_⟩
      rw [ENNReal.ofReal_mul (by norm_num)]
      exact ⟨le_rfl, le_rfl⟩
    correlation_short_bound := fun n S δ b f_H hδ hδ_max hb hf hdisj _ => by
      dsimp only
      unfold profileCorr
      have heq_tsum :
          (∑' p : {p : Unit // witnessMUnit.retainedPrime p},
            ENNReal.ofReal (Real.log (witnessMUnit.primeNorm p.1 : ℝ)) *
              ∑' j : ℕ+,
                ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
                  (∫⁻ x : Unit,
                    ENNReal.ofReal (∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => f_H i x) t) *
                      (∫⁻ ω : Unit,
                        ENNReal.ofReal (∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator
                          (fun _ => f_H i (x * witnessMUnit.h_p p.1 ω ^ (j : ℕ)))
                          (t + ((j : ℕ) : ℝ) * Real.log (witnessMUnit.primeNorm p.1 : ℝ))) ∂Measure.dirac ())
                    ∂Measure.dirac ())) =
          ∑' j : ℕ+,
            ENNReal.ofReal (Real.log 2) *
              ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
                (ENNReal.ofReal (∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => f_H i ()) t) *
                 ENNReal.ofReal (∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => f_H i ())
                   (t + ((j : ℕ) : ℝ) * Real.log 2))) := by
        let _ : Unique {p : Unit // witnessMUnit.retainedPrime p} :=
          ⟨⟨⟨(), trivial⟩⟩, fun ⟨(), _⟩ => rfl⟩
        rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, ← ENNReal.tsum_mul_left]
        congr 1; funext j
        congr 1
        apply lintegral_congr
        intro t
        simp [witnessMUnit]
      rw [heq_tsum]
      calc _ ≤ ∑ i : Fin n, ENNReal.ofReal (100 * (Real.exp (S i) * (b i) ^ 2)) :=
            witness_single_prime_corr_bound S δ b f_H hδ hδ_max hb hf hdisj
        _ ≤ profileMass (Measure.dirac ()) _ * profileMoment (Measure.dirac ()) _ +
            ∑ i : Fin n, ENNReal.ofReal (100 * (Real.exp (S i) * (b i) ^ 2)) :=
            le_add_self }

private lemma witnessMassPos :
    letI : MeasurableSpace Unit := witnessMU
    letI : Fintype (CosetSpace witnessMUnit.surj.Γ_K) := witnessFT
    letI : DecidableEq (CosetSpace witnessMUnit.surj.Γ_K) := witnessDE
    letI : TopologicalSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessTopDisc
    letI : T2Space (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessT2M
    letI : MeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessMM
    0 < profileMass (Measure.map
          (monomialProj witnessMUnit.surj witnessLUnit (fun i => (witnessMUnit.lam i).toUnitaryChar))
          (Measure.dirac ()))
        (bandProfile 0 (1 / 2) (fun _ => 1)) := by
  let _ : MeasurableSpace Unit := witnessMU
  let _ : MeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessMM
  unfold profileMass bandProfile
  have hinner : ∀ t : ℝ,
      ∫⁻ _ : MonomialElem Unit witnessMUnit.surj.Γ_K Unit,
        ENNReal.ofReal (Real.exp (-0 / 2) *
          (Set.Ico (0 : ℝ) (0 + 1 / 2)).indicator (fun _ => (1 : ℝ)) t)
        ∂Measure.map (monomialProj witnessMUnit.surj witnessLUnit
          (fun i => (witnessMUnit.lam i).toUnitaryChar)) (Measure.dirac ()) =
      ENNReal.ofReal ((Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) t) := by
    intro t
    have hmp : @Measurable Unit (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) witnessMU witnessMM
        (monomialProj witnessMUnit.surj witnessLUnit (fun i => (witnessMUnit.lam i).toUnitaryChar)) :=
      fun _ _ => trivial
    rw [lintegral_const, Measure.map_apply hmp MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
    simp
  simp_rw [hinner]
  have hind : (fun t : ℝ => ENNReal.ofReal ((Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) t)) =
      (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext t
    by_cases ht : t ∈ Set.Ico (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
  rw [hind, lintegral_indicator measurableSet_Ico, setLIntegral_one, Real.volume_Ico, sub_zero]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

private noncomputable def witnessCM : CMMarkingData where
  B_ring := ℂ
  instCommRing := inferInstance
  R_tr := ℝ
  instAddCommMonoid := inferInstance
  G_gal := Unit
  instFintype := inferInstance
  conj := starRingEnd ℂ
  hconj_invol := fun x => Complex.conj_conj x
  tr := Complex.reAddGroupHom
  β := Complex.I
  hβ_anti := by simp
  hβ_nondeg := fun x hx => by
    refine ⟨Complex.I * x, ?_⟩
    change (Complex.I * x * starRingEnd ℂ (Complex.I * x)).re ≠ 0
    have h1 : Complex.I * x * starRingEnd ℂ (Complex.I * x) = x * starRingEnd ℂ x := by
      rw [map_mul, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h1]
    have hre : (x * starRingEnd ℂ x).re = x.re ^ 2 + x.im ^ 2 := by
      simp [Complex.mul_re, sq]
    rw [hre]
    intro h0
    apply hx
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
    · simp only [Complex.zero_im]; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
  act := fun _ x => x
  hact_comm := fun _ _ _ _ => rfl
  g := 0
  B_alg := complexPlaneCentralizer 0
  hB_le := le_rfl
  hB_dim := by
    have hsub : Subsingleton (complexPlaneCentralizer 0) :=
      ⟨fun a b => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
    exact Module.finrank_zero_of_subsingleton

private noncomputable def witnessParamE1 : PureSemisimpleParameterInput (Fin 1) where
  weight := 0
  e := 1
  H_K := fun _ => Unit
  instGroupH := fun _ => inferInstance
  Γ_K := fun _ => Unit
  instGroupΓ := fun _ => inferInstance
  Place := fun _ => Unit
  dim_rep := fun _ => 0
  constituents := fun _ => witnessIrred
  LambdaZeta := witnessZeta
  LambdaR := witnessZeta
  product_eq := fun _ => by simp [witnessIrred]

/-- Concrete 42-element affine group `(ℤ/7ℤ)ˣ ⋉ (ℤ/7ℤ)` with multiplication
`(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, a₂ * b₁ + b₂)` for the non-vacuous 6-character Fermat
septic orbit witness. -/
private structure SepticAff7 where
  a : (ZMod 7)ˣ
  b : ZMod 7
deriving DecidableEq

private instance : Group SepticAff7 where
  mul x y := ⟨x.a * y.a, (y.a : ZMod 7) * x.b + y.b⟩
  one := ⟨1, 0⟩
  inv x := ⟨x.a⁻¹, -((x.a⁻¹ : (ZMod 7)ˣ) : ZMod 7) * x.b⟩
  mul_assoc x y z := by
    cases x with
    | mk a₁ b₁ =>
      cases y with
      | mk a₂ b₂ =>
        cases z with
        | mk a₃ b₃ =>
          show SepticAff7.mk ((a₁ * a₂) * a₃) ((a₃ : ZMod 7) * ((a₂ : ZMod 7) * b₁ + b₂) + b₃) =
            SepticAff7.mk (a₁ * (a₂ * a₃)) (((a₂ * a₃ : (ZMod 7)ˣ) : ZMod 7) * b₁ + ((a₃ : ZMod 7) * b₂ + b₃))
          congr 1
          · exact mul_assoc a₁ a₂ a₃
          · simp only [Units.val_mul]; ring
  one_mul x := by
    cases x with
    | mk a b =>
      show SepticAff7.mk (1 * a) ((a : ZMod 7) * 0 + b) = SepticAff7.mk a b
      simp
  mul_one x := by
    cases x with
    | mk a b =>
      show SepticAff7.mk (a * 1) (((1 : (ZMod 7)ˣ) : ZMod 7) * b + 0) = SepticAff7.mk a b
      simp
  inv_mul_cancel x := by
    cases x with
    | mk a b =>
      show SepticAff7.mk (a⁻¹ * a) ((a : ZMod 7) * (-((a⁻¹ : (ZMod 7)ˣ) : ZMod 7) * b) + b) =
        SepticAff7.mk 1 0
      congr 1
      · exact inv_mul_cancel a
      · have h1 : (a : ZMod 7) * (-((a⁻¹ : (ZMod 7)ˣ) : ZMod 7) * b) + b =
            -((a : ZMod 7) * ((a⁻¹ : (ZMod 7)ˣ) : ZMod 7)) * b + b := by ring
        rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        ring

private noncomputable def witnessZeta7 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma witnessZeta7_prim : IsPrimitiveRoot witnessZeta7 7 :=
  Complex.isPrimitiveRoot_exp 7 (by norm_num)

private lemma witnessZeta7_zmod_add (x y : ZMod 7) :
    witnessZeta7 ^ (x + y).val = witnessZeta7 ^ x.val * witnessZeta7 ^ y.val := by
  have hpow7 : witnessZeta7 ^ 7 = 1 := witnessZeta7_prim.pow_eq_one
  have hmod : (x + y).val = (x.val + y.val) % 7 := ZMod.val_add x y
  rw [hmod, ← pow_add]
  have hdiv := Nat.div_add_mod (x.val + y.val) 7
  calc witnessZeta7 ^ ((x.val + y.val) % 7)
      = (witnessZeta7 ^ 7) ^ ((x.val + y.val) / 7) * witnessZeta7 ^ ((x.val + y.val) % 7) := by
          rw [hpow7, one_pow, one_mul]
    _ = witnessZeta7 ^ (7 * ((x.val + y.val) / 7) + (x.val + y.val) % 7) := by
          rw [← pow_mul, ← pow_add]
    _ = witnessZeta7 ^ (x.val + y.val) := by rw [hdiv]

private noncomputable def witnessSeptic : FermatSepticOrbitData SepticAff7 :=
  let π7 : SepticAff7 →* (ZMod 7)ˣ :=
    { toFun := SepticAff7.a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  { π_7 := π7
    π_7_surj := fun a => ⟨⟨a, 0⟩, rfl⟩
    ξ := witnessZeta7
    hξ := witnessZeta7_prim
    T_septic :=
      { toFun := fun g => Matrix.of (fun r c =>
          if g.a * c = r then witnessZeta7 ^ ((c : ZMod 7) * g.b).val else 0)
        map_one' := by
          ext r c
          simp only [Matrix.of_apply, Matrix.one_apply]
          change (if (1 : (ZMod 7)ˣ) * c = r then witnessZeta7 ^ ((c : ZMod 7) * (0 : ZMod 7)).val else 0) = _
          simp [eq_comm]
        map_mul' := fun g₁ g₂ => by
          ext r c
          rw [Matrix.mul_apply]
          symm
          change (∑ k : (ZMod 7)ˣ,
              (if g₁.a * k = r then witnessZeta7 ^ ((k : ZMod 7) * g₁.b).val else 0) *
              (if g₂.a * c = k then witnessZeta7 ^ ((c : ZMod 7) * g₂.b).val else 0)) =
            if g₁.a * g₂.a * c = r then
              witnessZeta7 ^ ((c : ZMod 7) * ((g₂.a : ZMod 7) * g₁.b + g₂.b)).val else 0
          have hterm : ∀ k : (ZMod 7)ˣ,
              (if g₁.a * k = r then witnessZeta7 ^ ((k : ZMod 7) * g₁.b).val else 0) *
              (if g₂.a * c = k then witnessZeta7 ^ ((c : ZMod 7) * g₂.b).val else 0) =
              if k = g₂.a * c then
                (if g₁.a * (g₂.a * c) = r then
                  witnessZeta7 ^ (((g₂.a * c : (ZMod 7)ˣ) : ZMod 7) * g₁.b).val *
                  witnessZeta7 ^ ((c : ZMod 7) * g₂.b).val else 0)
              else 0 := by
            intro k
            by_cases hk : k = g₂.a * c
            · subst hk; simp
            · have hk' : g₂.a * c ≠ k := Ne.symm hk
              simp [hk, hk']
          simp_rw [hterm]
          rw [Finset.sum_ite_eq' Finset.univ (g₂.a * c)]
          simp only [Finset.mem_univ, ↓reduceIte, mul_assoc]
          split_ifs
          · rw [← witnessZeta7_zmod_add]
            congr 2
            simp only [Units.val_mul]
            ring
          · rfl }
    P_basis := 1
    charLines := fun c =>
      { toFun := fun h => witnessZeta7 ^ ((c : ZMod 7) * h.1.b).val
        map_one' := by
          change witnessZeta7 ^ ((c : ZMod 7) * (0 : ZMod 7)).val = 1
          simp
        map_mul' := fun x y => by
          have hy : y.1.a = 1 := y.2
          change witnessZeta7 ^ ((c : ZMod 7) * ((y.1.a : ZMod 7) * x.1.b + y.1.b)).val =
            witnessZeta7 ^ ((c : ZMod 7) * x.1.b).val * witnessZeta7 ^ ((c : ZMod 7) * y.1.b).val
          rw [hy, Units.val_one, one_mul, mul_add, witnessZeta7_zmod_add] }
    charLines_injective := fun c₁ c₂ heq => by
      have h1 : (⟨1, 1⟩ : SepticAff7) ∈ π7.ker := rfl
      have hval : witnessZeta7 ^ ((c₁ : ZMod 7) * 1).val =
          witnessZeta7 ^ ((c₂ : ZMod 7) * 1).val :=
        DFunLike.congr_fun heq ⟨⟨1, 1⟩, h1⟩
      simp only [mul_one] at hval
      have hv : (c₁ : ZMod 7).val = (c₂ : ZMod 7).val :=
        witnessZeta7_prim.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (c₁ : ZMod 7).val_lt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (c₂ : ZMod 7).val_lt))
          hval
      apply Units.ext
      have hz : (((c₁ : ZMod 7).val : ℕ) : ZMod 7) = (((c₂ : ZMod 7).val : ℕ) : ZMod 7) := by
        rw [hv]
      simpa [ZMod.natCast_zmod_val] using hz
    splits_over_cyclotomic := fun h => by
      have ha : h.1.a = 1 := h.2
      ext r c
      have hinv1 : ((1 : (Matrix (ZMod 7)ˣ (ZMod 7)ˣ ℂ)ˣ).inv) = 1 := rfl
      rw [Units.val_one, one_mul, hinv1, mul_one, Matrix.diagonal_apply]
      change (if h.1.a * c = r then witnessZeta7 ^ ((c : ZMod 7) * h.1.b).val else 0) =
        if r = c then witnessZeta7 ^ ((r : ZMod 7) * h.1.b).val else 0
      rw [ha, one_mul]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, Ne.symm hrc]
    orbit_perm := fun g h hh hh' c => by
      have ha : h.a = 1 := hh
      change witnessZeta7 ^ ((c : ZMod 7) * (g⁻¹ * h * g).b).val =
        witnessZeta7 ^ (((g.a * c : (ZMod 7)ˣ) : ZMod 7) * h.b).val
      have hb : (g⁻¹ * h * g).b = (g.a : ZMod 7) * h.b := by
        cases g with
        | mk ga gb =>
          cases h with
          | mk ha' hb' =>
            change ha' = 1 at ha
            subst ha
            change (ga : ZMod 7) * ((1 : ZMod 7) * (-((ga⁻¹ : (ZMod 7)ˣ) : ZMod 7) * gb) + hb') + gb =
              (ga : ZMod 7) * hb'
            have hinv : (ga : ZMod 7) * ((ga⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            calc (ga : ZMod 7) * ((1 : ZMod 7) * (-((ga⁻¹ : (ZMod 7)ˣ) : ZMod 7) * gb) + hb') + gb
                = -((ga : ZMod 7) * ((ga⁻¹ : (ZMod 7)ˣ) : ZMod 7)) * gb + (ga : ZMod 7) * hb' + gb := by ring
              _ = (ga : ZMod 7) * hb' := by rw [hinv]; ring
      rw [hb]
      congr 2
      simp only [Units.val_mul]
      ring
    hodgeJump := fun g =>
      @ite ℤ (∃ a b : ℕ, a + b ≤ 4 ∧
        witnessZeta7 ^ (((π7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7)).val) = witnessZeta7 ^ (1 : ℕ) ∧
        witnessZeta7 ^ (((π7 g : ZMod 7) * (((b : ℤ) - 6 : ℤ) : ZMod 7)).val) = witnessZeta7 ^ (1 : ℕ))
        (Classical.propDecidable _) 1 0
    scholze_comparison := fun g => by
      split_ifs with h
      · exact ⟨Or.inr rfl, ⟨fun _ => h, fun _ => rfl⟩⟩
      · exact ⟨Or.inl rfl, ⟨fun h0 => by norm_num at h0, fun h' => absurd h' h⟩⟩ }

/-- Concrete smooth quadric surface witness (`r = 4, m = 2, ζ = -1`) for `DiagonalActionData`,
exercising the genuine `D = μ_2^4 / μ_2` action on 1-dimensional primitive `H^2`. -/
private noncomputable def witnessDiag :
    DiagonalActionData (G_K := Unit) (ι_diag := Fin 1) (1 : Unit →* Matrix (Fin 1) (Fin 1) ℂ)
      4 2 (-1 : ℂ) where
  hr := by norm_num
  hm := by norm_num
  hζ := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl => ?_⟩
    by_contra hndvd
    have hodd : l % 2 = 1 := by omega
    have hdiv := Nat.div_add_mod l 2
    have hpow : (-1 : ℂ) ^ l = -1 := by
      rw [← hdiv, pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, hodd, pow_one]
    rw [hpow] at hl
    norm_num at hl
  H_diag := ⊤
  H_diag_fi := inferInstance
  actD := fun d => ((-1 : ℂ) ^ (∑ i : Fin 4, (d i).val)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  actD_zero := by simp
  actD_add := fun d₁ d₂ => by
    have hneg1 : ∀ a b : ℕ, (-1 : ℂ) ^ ((a + b) % 2) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := by
      intro a b
      have hdiv := Nat.div_add_mod (a + b) 2
      calc (-1 : ℂ) ^ ((a + b) % 2)
          = ((-1 : ℂ) ^ 2) ^ ((a + b) / 2) * (-1 : ℂ) ^ ((a + b) % 2) := by
              rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]
        _ = (-1 : ℂ) ^ (2 * ((a + b) / 2) + (a + b) % 2) := by rw [← pow_mul, ← pow_add]
        _ = (-1 : ℂ) ^ (a + b) := by rw [hdiv]
        _ = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := pow_add _ _ _
    have hprod : (-1 : ℂ) ^ (∑ i : Fin 4, (d₁ i + d₂ i).val) =
        (-1 : ℂ) ^ (∑ i : Fin 4, (d₁ i).val) * (-1 : ℂ) ^ (∑ i : Fin 4, (d₂ i).val) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [ZMod.val_add]
      exact hneg1 (d₁ i).val (d₂ i).val
    change ((-1 : ℂ) ^ (∑ i : Fin 4, (d₁ i + d₂ i).val)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (((-1 : ℂ) ^ (∑ i : Fin 4, (d₁ i).val)) • 1) * (((-1 : ℂ) ^ (∑ i : Fin 4, (d₂ i).val)) • 1)
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← hprod]
  actD_const := fun lam => by
    have hsum : ∑ _ : Fin 4, lam.val = 2 * (2 * lam.val) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [hsum, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_smul]
  actD_comm := fun _ _ => by simp
  lefschetz_fixed_locus := fun d => by
    have htrace : Matrix.trace
        (((-1 : ℂ) ^ (∑ i : Fin 4, (d i).val)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        (-1 : ℂ) ^ (∑ i : Fin 4, (d i).val) := by
      simp [Matrix.trace]
    rw [htrace]
    have hzmod2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hsum_bc : blockCount d 0 + blockCount d 1 = 4 := by
      unfold blockCount
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (p := fun i : Fin 4 => d i = 0)
      have hnot : (Finset.univ.filter (fun i : Fin 4 => ¬ d i = 0)) =
          Finset.univ.filter (fun i : Fin 4 => d i = 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hzmod2 (d i) with h0 | h1'
        · simp [h0]
        · simp [h1']
      rw [hnot] at hpart
      simpa using hpart
    have hval_sum : ∑ i : Fin 4, (d i).val = blockCount d 1 := by
      unfold blockCount
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases hzmod2 (d i) with h0 | h1'
      · simp [h0]
      · simp only [h1', ↓reduceIte]; rfl
    have hpar : (-1 : ℂ) ^ (blockCount d 0) = (-1 : ℂ) ^ (blockCount d 1) := by
      have hev : (blockCount d 0 + blockCount d 1) = 2 * 2 := by omega
      have hmul : (-1 : ℂ) ^ (blockCount d 0) * (-1 : ℂ) ^ (blockCount d 1) = 1 := by
        rw [← pow_add, hev, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
      have hsq : (-1 : ℂ) ^ (blockCount d 1) * (-1 : ℂ) ^ (blockCount d 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
      linear_combination (-1 : ℂ) ^ (blockCount d 1) * hmul - (-1 : ℂ) ^ (blockCount d 0) * hsq
    rw [hval_sum]
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    unfold diagBlockEulerQ
    push_cast
    have hsumC : (blockCount d 0 : ℂ) + (blockCount d 1 : ℂ) = 4 := by exact_mod_cast hsum_bc
    rw [hpar]
    ring_nf
    linear_combination -hsumC
  charDecomp_from_trace := fun _ =>
    ⟨⊤, inferInstance, fun _ => LinearMap.id,
      fun _ => rfl,
      fun i j hij => absurd (Subsingleton.elim i j) hij,
      by simp,
      fun _ h0 => by
        have := LinearMap.congr_fun h0 (fun _ => (1 : ℂ))
        have h1 := congrFun this 0
        simp at h1,
      fun _ _ _ => rfl⟩

theorem weil_theory_nonvacuous_proof :
    Nonempty CMMarkingData ∧
    (∃ (_ : MeasurableSpace Unit)
       (M : GoelRMProp21Input Unit Unit Unit Unit Unit (Measure.dirac ()) Unit)
       (L : CosetLifts M.surj)
       (_ : Fintype (CosetSpace M.surj.Γ_K))
       (_ : DecidableEq (CosetSpace M.surj.Γ_K))
       (_ : TopologicalSpace (MonomialElem Unit M.surj.Γ_K Unit))
       (_ : T2Space (MonomialElem Unit M.surj.Γ_K Unit))
       (_ : MeasurableSpace (MonomialElem Unit M.surj.Γ_K Unit))
       (_ : OpensMeasurableSpace (MonomialElem Unit M.surj.Γ_K Unit))
       (BI : GoelRMBandsInput M L Set.univ),
      M.retainedPrime () ∧
      Nonempty (SchappacherCMInput M.surj.Γ_K Unit (fun _ => True) Unit Unit M.psi (fun _ _ => 1)) ∧
      0 < profileMass (BI.μ_H.map (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar)))
            (bandProfile 0 (1 / 2) (fun _ => 1))) ∧
    (∃ (P : PureSemisimpleParameterInput (Fin 1)),
      Nonempty (DedekindERHInput P.LambdaZeta)) ∧
    (∃ (LambdaZeta : ℂ → ℂ)
       (J : JohanssonAttachData (G_K := Unit) (ι := Fin 1 × Fin 1) 1 LambdaZeta
         (tensorMatrixHom (1 : Unit →* Matrix (Fin 1) (Fin 1) ℂ)
           (1 : Unit →* Matrix (Fin 1) (Fin 1) ℂ)) 0 (Fin 1)),
      J.weilParam.e = 1 ∧ Nonempty (DedekindERHInput LambdaZeta)) ∧
    (∃ (T_diag : Unit →* Matrix (Fin 1) (Fin 1) ℂ),
      Nonempty (DiagonalActionData T_diag 4 2 (-1 : ℂ))) ∧
    (∃ (G : Type) (_ : Group G), Nonempty (FermatSepticOrbitData G)) := by
  let _ : MeasurableSpace Unit := witnessMU
  let _ : Fintype (CosetSpace witnessMUnit.surj.Γ_K) := witnessFT
  let _ : DecidableEq (CosetSpace witnessMUnit.surj.Γ_K) := witnessDE
  let _ : TopologicalSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessTopDisc
  let _ : T2Space (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessT2M
  let _ : MeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessMM
  let _ : OpensMeasurableSpace (MonomialElem Unit witnessMUnit.surj.Γ_K Unit) := witnessOMS
  let Sch_unit : SchappacherCMInput witnessMUnit.surj.Γ_K Unit (fun _ => True) Unit Unit
      witnessMUnit.psi (fun _ _ => 1) :=
    { eps := fun _ =>
        { toFun := 1
          norm_eq_one := fun _ => by simp }
      exp := fun _ _ => 0
      frobArith := fun _ => 1
      factorization := fun _ _ _ => by
        change (1 : ℂ) = (1 : ℂ) * ∏ _ : Unit, (1 : ℂ) ^ (0 : ℤ)
        simp }
  let J_unit : JohanssonAttachData (G_K := Unit) (ι := Fin 1 × Fin 1) 1 witnessZeta
      (tensorMatrixHom (1 : Unit →* Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Unit →* Matrix (Fin 1) (Fin 1) ℂ)) 0 (Fin 1) :=
    { weilParam := witnessParamE1
      zeta_eq := rfl
      goodPrimeNorm := 2
      goodPrimeNorm_gt_one := by norm_num
      modulus_match := by simp [witnessParamE1]
      Lambda_r := witnessZeta
      shift_by_weight := fun _ => by simp [witnessParamE1]
      trivial_requires_int_half := fun _ => ⟨0, rfl⟩
      even_inv_match := fun _ => by
        change 1 = tateTwistedInvDim _ _ _
        unfold tateTwistedInvDim
        have htop : fixedSubspace (twistByUnitChar
            (tensorMatrixHom (1 : Unit →* Matrix (Fin 1) (Fin 1) ℂ)
              (1 : Unit →* Matrix (Fin 1) (Fin 1) ℂ))
            (unitCharZPow (1 : Unit →* ℂˣ) (0 / 2))) = ⊤ := by
          ext v
          simp only [Submodule.mem_top, iff_true]
          intro g
          simp [twistByUnitChar, tensorMatrixHom, unitCharZPow]
        rw [htop, finrank_top, Module.finrank_pi]
        simp }
  exact ⟨⟨witnessCM⟩,
    ⟨witnessMU, witnessMUnit, witnessLUnit, witnessFT, witnessDE, witnessTopDisc,
      witnessT2M, witnessMM, witnessOMS, witnessBIUnit, trivial, ⟨Sch_unit⟩, witnessMassPos⟩,
    ⟨witnessParam, ⟨witnessZeta_dedekind⟩⟩,
    ⟨witnessZeta, J_unit, rfl, ⟨witnessZeta_dedekind⟩⟩,
    ⟨1, ⟨witnessDiag⟩⟩,
    ⟨SepticAff7, inferInstance, ⟨witnessSeptic⟩⟩⟩

end GrhAlgebraicWeil
