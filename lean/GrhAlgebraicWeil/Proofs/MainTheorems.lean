-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrhAlgebraicWeil.Defs.Basic
public import GrhAlgebraicWeil.Defs.Inputs
import GrhAlgebraicWeil.Proofs.Geometry
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace GrhAlgebraicWeil

open scoped Topology BigOperators Matrix
open Filter MeasureTheory

/-! ## Section 3.3, Section 3.4, Theorem 1.1, Theorem 4.1, and Corollary 4.1 -/

theorem genuine_rep_trace_and_invariants_proof
    {H_K Γ_K Place : Type*} [Group H_K] [Group Γ_K] {d : ℕ}
    (label : H_K →* Γ_K) (ρ : MatrixRep Γ_K d) (lam : H_K →* ℂ)
    (retainedPlace : Place → Prop) (h_v : Place → H_K) (psi : Place → ℂ) :
    let U : MatrixRep H_K d := (ρ.dual.comp label).twist lam
    (∀ (h_v0 : H_K) (Φ_v c : Γ_K) (j : ℕ), label h_v0 = c⁻¹ * Φ_v⁻¹ * c →
      Matrix.trace (U.toFun h_v0 ^ j) = (lam h_v0) ^ j * Matrix.trace (ρ.toFun Φ_v ^ j)) ∧
    (Function.Surjective label → HasNoInvariants ρ → HasNoInvariants (ρ.comp label)) ∧
    (∀ (N : ℕ), (∀ g : Γ_K, ρ.toFun g ^ N = 1) →
      (∃ v : Fin d → ℂ, v ≠ 0 ∧ ∀ h : H_K, U.toFun h *ᵥ v = v) →
      ∀ h : H_K, (lam h) ^ N = 1) ∧
    (InvariantVanishingHypothesis label ρ lam retainedPlace h_v psi → HasNoInvariants U) := by
  dsimp only
  have h1 : ∀ (h_v : H_K) (Φ_v c : Γ_K) (j : ℕ), label h_v = c⁻¹ * Φ_v⁻¹ * c →
      Matrix.trace (((ρ.dual.comp label).twist lam).toFun h_v ^ j) =
        (lam h_v) ^ j * Matrix.trace (ρ.toFun Φ_v ^ j) := by
    intro h_v Φ_v c j hlbl
    have hinv : (label h_v)⁻¹ = c⁻¹ * Φ_v * c := by
      rw [hlbl]
      simp [mul_inv_rev, mul_assoc]
    have hU : ((ρ.dual.comp label).twist lam).toFun h_v =
        lam h_v • (ρ.toFun (c⁻¹ * Φ_v * c))ᵀ := by
      simp [MatrixRep.twist, MatrixRep.comp, MatrixRep.dual, hinv]
    rw [hU, smul_pow, Matrix.trace_smul, smul_eq_mul]
    congr 1
    have hT : ∀ k : ℕ, ((ρ.toFun (c⁻¹ * Φ_v * c))ᵀ) ^ k = (ρ.toFun (c⁻¹ * Φ_v * c) ^ k)ᵀ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, ← Matrix.transpose_mul, ← pow_succ']
    rw [hT, Matrix.trace_transpose, ← map_pow]
    have hconj_pow : (c⁻¹ * Φ_v * c) ^ j = c⁻¹ * Φ_v ^ j * c := by
      induction j with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp [mul_assoc]
    rw [hconj_pow, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul,
      mul_inv_cancel, map_one, one_mul, map_pow]
  have h2 : ∀ (τ : MatrixRep Γ_K d),
      Function.Surjective label → HasNoInvariants τ → HasNoInvariants (τ.comp label) := by
    intro τ hsurj hno v hv
    apply hno v
    intro g
    rcases hsurj g with ⟨h, hh⟩
    have := hv h
    simpa [MatrixRep.comp, hh] using this
  have h3 : ∀ (N : ℕ), (∀ g : Γ_K, ρ.toFun g ^ N = 1) →
      (∃ v : Fin d → ℂ, v ≠ 0 ∧ ∀ h : H_K, ((ρ.dual.comp label).twist lam).toFun h *ᵥ v = v) →
      ∀ h : H_K, (lam h) ^ N = 1 := by
    intro N hexp ⟨v, hv_ne, hv_fix⟩ h
    have hpow_fix : ∀ k : ℕ, (((ρ.dual.comp label).twist lam).toFun h ^ k) *ᵥ v = v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        exact hv_fix h
    have hN := hpow_fix N
    have hpow : (((ρ.dual.comp label).twist lam).toFun h) ^ N =
        (lam h) ^ N • ((ρ.toFun (label h)⁻¹) ^ N)ᵀ := by
      change (lam h • (ρ.toFun (label h)⁻¹)ᵀ) ^ N = _
      rw [smul_pow]
      congr 1
      have hT : ∀ k : ℕ, ((ρ.toFun (label h)⁻¹)ᵀ) ^ k = (ρ.toFun (label h)⁻¹ ^ k)ᵀ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, ← Matrix.transpose_mul, ← pow_succ']
      exact hT N
    rw [hpow, hexp (label h)⁻¹, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hN
    have hcoord : ∃ i : Fin d, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    rcases hcoord with ⟨i, hi⟩
    have hci := congrFun hN i
    simp only [Pi.smul_apply, smul_eq_mul] at hci
    have hmul : ((lam h) ^ N - 1) * v i = 0 := by linear_combination hci
    have hsub := (mul_eq_zero.mp hmul).resolve_right hi
    exact sub_eq_zero.mp hsub
  refine ⟨h1, h2 ρ, h3, ?_⟩
  intro hhyp
  cases hhyp with
  | finitePsi hlam _ hsurj hnoinv =>
    intro v hv
    apply h2 ρ.dual hsurj hnoinv v
    intro h
    have := hv h
    simpa [MatrixRep.twist, hlam] using this
  | infinitePsi IdeleClassGrp N hN_pos hexp hmatch psiGlobal hpsi_cont unif hunif_match hdense hpsi_inf =>
    intro v hv
    by_contra hv_ne
    have hall : ∀ h : H_K, (lam h) ^ N = 1 := h3 N hexp ⟨v, hv_ne, hv⟩
    let K_sub : Subgroup IdeleClassGrp :=
      { carrier := {x : IdeleClassGrp | (psiGlobal x) ^ N = 1}
        mul_mem' := fun {a b} ha hb => by
          change psiGlobal a ^ N = 1 at ha
          change psiGlobal b ^ N = 1 at hb
          change psiGlobal (a * b) ^ N = 1
          rw [map_mul, mul_pow, ha, hb, mul_one]
        one_mem' := by
          change psiGlobal 1 ^ N = 1
          simp
        inv_mem' := fun {a} ha => by
          change psiGlobal a ^ N = 1 at ha
          change psiGlobal a⁻¹ ^ N = 1
          have hmul : psiGlobal a * psiGlobal a⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel, map_one]
          have hpow : (psiGlobal a) ^ N * (psiGlobal a⁻¹) ^ N = 1 := by
            rw [← mul_pow, hmul, one_pow]
          rw [ha, one_mul] at hpow
          exact hpow }
    have hK_closed : IsClosed (K_sub : Set IdeleClassGrp) :=
      isClosed_singleton.preimage (hpsi_cont.pow N)
    have hsub_gen : unif '' {pl : Place | retainedPlace pl} ⊆ (K_sub : Set IdeleClassGrp) := by
      rintro _ ⟨pl, hpl, rfl⟩
      change (psiGlobal (unif pl)) ^ N = 1
      rw [hunif_match pl hpl, ← hmatch pl hpl]
      exact hall (h_v pl)
    have hcl_sub : (Subgroup.closure (unif '' {pl : Place | retainedPlace pl}) :
        Set IdeleClassGrp) ⊆ (K_sub : Set IdeleClassGrp) :=
      (Subgroup.closure_le K_sub).mpr hsub_gen
    have hcl_le : closure (Subgroup.closure (unif '' {pl : Place | retainedPlace pl}) :
        Set IdeleClassGrp) ⊆ (K_sub : Set IdeleClassGrp) :=
      closure_minimal hcl_sub hK_closed
    rcases hpsi_inf N hN_pos with ⟨x, hx⟩
    have hx_mem : x ∈ (K_sub : Set IdeleClassGrp) := hcl_le (hdense.symm ▸ Set.mem_univ x)
    exact hx hx_mem

/-- Helper: `HasLaurentOrderAt f s₀ m` with `0 ≤ m` implies `DifferentiableAt ℂ f s₀`. -/
lemma differentiableAt_of_hasLaurentOrderAt_nonneg {f : ℂ → ℂ} {s₀ : ℂ} {m : ℤ}
    (h : HasLaurentOrderAt f s₀ m) (hm : 0 ≤ m) : DifferentiableAt ℂ f s₀ := by
  rcases h with ⟨g, hg, _, hev, hval⟩
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm
  have heq : f =ᶠ[𝓝 s₀] fun s => (s - s₀) ^ m.toNat * g s := by
    rw [Filter.EventuallyEq]
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with s hs
    by_cases hss : s = s₀
    · subst hss
      simp only [sub_self]
      exact hval hm
    · have h1 := hs hss
      rw [h1, ← hm_eq, zpow_natCast, Int.toNat_natCast]
  have hdiff : DifferentiableAt ℂ (fun s => (s - s₀) ^ m.toNat * g s) s₀ :=
    ((differentiableAt_id.sub (differentiableAt_const s₀)).pow _).mul hg.differentiableAt
  exact hdiff.congr_of_eventuallyEq heq

/-- Helper: finite products of `OrderAtMostOne` functions have `OrderAtMostOne`. -/
lemma orderAtMostOne_finset_prod {κ : Type*} (s : Finset κ) (f : κ → ℂ → ℂ)
    (hf : ∀ i ∈ s, OrderAtMostOne (f i)) :
    OrderAtMostOne (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε _
    refine ⟨1, one_pos, ?_⟩
    intro z
    simp only [Finset.prod_empty, norm_one, one_mul]
    exact Real.one_le_exp (by positivity)
  | insert a s ha ih =>
    intro ε hε
    have hfa := hf a (Finset.mem_insert_self a s) (ε / 2) (half_pos hε)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (ε / 2) (half_pos hε)
    rcases hfa with ⟨C₁, hC₁, h1⟩
    rcases hfs with ⟨C₂, hC₂, h2⟩
    set R0 : ℝ := (2 : ℝ) ^ ((2 : ℝ) / ε)
    have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos (by norm_num) _
    set M : ℝ := 2 * R0 ^ (1 + ε / 2)
    have hM_nonneg : 0 ≤ M := by positivity
    refine ⟨C₁ * C₂ * Real.exp M, by positivity, ?_⟩
    intro z
    dsimp only
    rw [Finset.prod_insert ha, norm_mul]
    have hmul : ‖f a z‖ * ‖∏ i ∈ s, f i z‖ ≤
        (C₁ * Real.exp (‖z‖ ^ (1 + ε / 2))) * (C₂ * Real.exp (‖z‖ ^ (1 + ε / 2))) :=
      mul_le_mul (h1 z) (h2 z) (norm_nonneg _) (by positivity)
    have hexp_bound : 2 * ‖z‖ ^ (1 + ε / 2) ≤ M + ‖z‖ ^ (1 + ε) := by
      by_cases hle : ‖z‖ ≤ R0
      · have hpow : ‖z‖ ^ (1 + ε / 2) ≤ R0 ^ (1 + ε / 2) :=
          Real.rpow_le_rpow (norm_nonneg z) hle (by linarith)
        have hnonneg : 0 ≤ ‖z‖ ^ (1 + ε) := Real.rpow_nonneg (norm_nonneg z) _
        linarith
      · push Not at hle
        have hz_pos : 0 < ‖z‖ := lt_trans hR0_pos hle
        have hge2 : (2 : ℝ) ≤ ‖z‖ ^ (ε / 2) := by
          have h1' : R0 ^ (ε / 2) ≤ ‖z‖ ^ (ε / 2) :=
            Real.rpow_le_rpow (le_of_lt hR0_pos) (le_of_lt hle) (by linarith)
          have h2' : R0 ^ (ε / 2) = 2 := by
            dsimp [R0]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hcancel : (2 : ℝ) / ε * (ε / 2) = 1 := by field_simp
            rw [hcancel, Real.rpow_one]
          linarith
        have hprod : 2 * ‖z‖ ^ (1 + ε / 2) ≤ ‖z‖ ^ (ε / 2) * ‖z‖ ^ (1 + ε / 2) :=
          mul_le_mul_of_nonneg_right hge2 (Real.rpow_nonneg (norm_nonneg z) _)
        have hadd : ‖z‖ ^ (ε / 2) * ‖z‖ ^ (1 + ε / 2) = ‖z‖ ^ (1 + ε) := by
          rw [← Real.rpow_add hz_pos]
          congr 1; ring
        linarith
    calc ‖f a z‖ * ‖∏ i ∈ s, f i z‖
        ≤ (C₁ * Real.exp (‖z‖ ^ (1 + ε / 2))) * (C₂ * Real.exp (‖z‖ ^ (1 + ε / 2))) := hmul
      _ = C₁ * C₂ * Real.exp (2 * ‖z‖ ^ (1 + ε / 2)) := by
          rw [show (C₁ * Real.exp (‖z‖ ^ (1 + ε / 2))) * (C₂ * Real.exp (‖z‖ ^ (1 + ε / 2))) =
              C₁ * C₂ * (Real.exp (‖z‖ ^ (1 + ε / 2)) * Real.exp (‖z‖ ^ (1 + ε / 2))) by ring,
            ← Real.exp_add, two_mul]
      _ ≤ C₁ * C₂ * Real.exp (M + ‖z‖ ^ (1 + ε)) := by
          gcongr
      _ = C₁ * C₂ * Real.exp M * Real.exp (‖z‖ ^ (1 + ε)) := by
          rw [Real.exp_add]; ring

/-- Helper: `HasPoleOrderAt f s₀ 1` and `Entire Q` with `Q s₀ ≠ 0` imply
`HasPoleOrderAt (fun s => f s ^ e * Q s) s₀ e` (including `e = 0` regular nonzero!). -/
lemma hasPoleOrderAt_pow_mul_entire {f Q : ℂ → ℂ} {s₀ : ℂ} {e : ℕ}
    (hf : HasPoleOrderAt f s₀ 1) (hQ_ent : Entire Q) (hQ_ne : Q s₀ ≠ 0) :
    HasPoleOrderAt (fun s => f s ^ e * Q s) s₀ e := by
  rcases hf with ⟨g, hg, hg0, hev, _⟩
  refine ⟨fun s => g s ^ e * Q s, (hg.pow e).mul (hQ_ent.analyticAt s₀),
    mul_ne_zero (pow_ne_zero e hg0) hQ_ne, ?_, ?_⟩
  · filter_upwards [hev] with s hs
    rw [hs, mul_pow]
    have hpow : ((s - s₀) ^ (-(1 : ℤ))) ^ e = (s - s₀) ^ (-(e : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1; ring
    simp only [Nat.cast_one]
    rw [hpow]
    ring
  · intro h0
    have he0 : e = 0 := by omega
    subst he0
    simp

/-- Helper: `OmittedLocalFactors.eval` is differentiable and nonzero on `Re s > 0`,
proved directly from `local_euler_and_gamma_units`! -/
lemma omittedLocalFactors_unit_of
    (F : OmittedLocalFactors)
    (h_units :
      (∀ (n : ℕ) (q : ℝ) (α : Fin n → ℂ), 1 < q → (∀ j, ‖α j‖ = 1) →
        ∀ s : ℂ, 0 < s.re →
          DifferentiableAt ℂ (localEulerFactor q α) s ∧ localEulerFactor q α s ≠ 0) ∧
      (∀ (δ : ℕ), δ = 0 ∨ δ = 1 → ∀ s : ℂ, 0 < s.re →
        DifferentiableAt ℂ (fun z => gammaR (z + (δ : ℂ))) s ∧ gammaR (s + (δ : ℂ)) ≠ 0) ∧
      (∀ (m : ℤ) (s : ℂ), 0 < s.re →
        DifferentiableAt ℂ (fun z => gammaC (z + ((|m| : ℤ) : ℂ) / 2)) s ∧
          gammaC (s + ((|m| : ℤ) : ℂ) / 2) ≠ 0)) :
    ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ F.eval s ∧ F.eval s ≠ 0 := by
  intro s hs
  have h1 : DifferentiableAt ℂ (fun z => ∏ i : Fin F.nFin, localEulerFactor (F.qFin i) (F.eigFin i) z) s := by
    have hfun : (fun z => ∏ i : Fin F.nFin, localEulerFactor (F.qFin i) (F.eigFin i) z) =
        ∏ i : Fin F.nFin, localEulerFactor (F.qFin i) (F.eigFin i) := by
      funext z; simp
    rw [hfun]
    exact DifferentiableAt.finsetProd (fun i _ => (h_units.1 _ _ _ (F.qFin_gt_one i) (F.eigFin_unitary i) s hs).1)
  have h2 : DifferentiableAt ℂ (fun z => ∏ i : Fin F.nReal, gammaR (z + (F.deltaReal i : ℂ))) s := by
    have hfun : (fun z => ∏ i : Fin F.nReal, gammaR (z + (F.deltaReal i : ℂ))) =
        ∏ i : Fin F.nReal, (fun z => gammaR (z + (F.deltaReal i : ℂ))) := by
      funext z; simp
    rw [hfun]
    exact DifferentiableAt.finsetProd (fun i _ => (h_units.2.1 _ (F.deltaReal_valid i) s hs).1)
  have h3 : DifferentiableAt ℂ (fun z => ∏ i : Fin F.nComplex, gammaC (z + ((|F.mComplex i| : ℤ) : ℂ) / 2)) s := by
    have hfun : (fun z => ∏ i : Fin F.nComplex, gammaC (z + ((|F.mComplex i| : ℤ) : ℂ) / 2)) =
        ∏ i : Fin F.nComplex, (fun z => gammaC (z + ((|F.mComplex i| : ℤ) : ℂ) / 2)) := by
      funext z; simp
    rw [hfun]
    exact DifferentiableAt.finsetProd (fun i _ => (h_units.2.2 _ s hs).1)
  refine ⟨(((F.expUnit_entire s).mul h1).mul h2).mul h3, ?_⟩
  unfold OmittedLocalFactors.eval
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (F.expUnit_ne_zero s) ?_) ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => (h_units.1 _ _ _ (F.qFin_gt_one i) (F.eigFin_unitary i) s hs).2)
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => (h_units.2.1 _ (F.deltaReal_valid i) s hs).2)
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => (h_units.2.2 _ s hs).2)

/-- Analytic continuation of the Abel-Laplace identity from `Re z > 1/2` to `Re z > 0`
via Mathlib's identity theorem on the open right half-plane `{z : ℂ | 0 < z.re}`. -/
lemma abel_laplace_continue_to_right_half_plane
    {Place : Type*} {retainedPlace : Place → Prop} {placeNorm : Place → ℕ}
    {traceCoeff : Place → ℕ → ℂ} {B : ℂ → ℂ} {C_T : ℝ}
    (hB_holo : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ B s)
    (hB_ne : ∀ s : ℂ, 1 / 2 < s.re → B s ≠ 0)
    (hhasSum : ∀ s : ℂ, 1 < s.re →
      HasSum
        (fun p : {p : Place × ℕ+ // retainedPlace p.1} =>
          ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) *
            traceCoeff p.1.1 (p.1.2 : ℕ) *
            ((placeNorm p.1.1 : ℂ) ^ (-((p.1.2 : ℕ) : ℂ) * s)))
        (-(deriv B s / B s)))
    (hwt : ∀ x : ℝ, 2 ≤ x →
      ‖∑' p : {p : Place × ℕ+ // retainedPlace p.1 ∧
          ((placeNorm p.1 : ℝ) ^ (p.2 : ℕ)) ≤ x},
        ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) * traceCoeff p.1.1 (p.1.2 : ℕ)‖ ≤
        C_T * Real.sqrt x * (Real.log (2 * x)) ^ 2)
    (AB : AbelLaplaceBridgeInput retainedPlace placeNorm traceCoeff B C_T) (α : ℝ) :
    ∀ z : ℂ, 0 < z.re →
      -(deriv B (1 / 2 + Complex.I * α + z) / B (1 / 2 + Complex.I * α + z)) =
        z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
          Complex.exp (-z * (X : ℂ)) *
            smoothedPrimeSum retainedPlace placeNorm traceCoeff α X := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  let lhs : ℂ → ℂ := fun z => -(deriv B (1 / 2 + Complex.I * α + z) / B (1 / 2 + Complex.I * α + z))
  let rhs : ℂ → ℂ := fun z => z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
    Complex.exp (-z * (X : ℂ)) * smoothedPrimeSum retainedPlace placeNorm traceCoeff α X
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; simp; exact hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : 0 < a * x.re := mul_pos ha_pos hx
      have h2 : 0 ≤ b * y.re := mul_nonneg hb (le_of_lt hy)
      linarith
  have hΩ_preconn : IsPreconnected Ω := hΩ_conv.isPreconnected
  have hlhs_diff : DifferentiableOn ℂ lhs Ω := by
    intro z hz
    have hre : 1 / 2 < (1 / 2 + Complex.I * α + z).re := by
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero]
      linarith [show 0 < z.re from hz]
    have hU_open : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hB_diffOn : DifferentiableOn ℂ B {w : ℂ | 1 / 2 < w.re} :=
      fun w hw => (hB_holo w hw).differentiableWithinAt
    have hB_deriv_diff : DifferentiableAt ℂ (deriv B) (1 / 2 + Complex.I * α + z) :=
      (hB_diffOn.deriv hU_open).differentiableAt (hU_open.mem_nhds hre)
    have hshift : DifferentiableAt ℂ (fun w : ℂ => 1 / 2 + Complex.I * α + w) z :=
      (differentiableAt_const _).add differentiableAt_id
    have hnum : DifferentiableAt ℂ (fun w => deriv B (1 / 2 + Complex.I * α + w)) z :=
      hB_deriv_diff.comp z hshift
    have hden : DifferentiableAt ℂ (fun w => B (1 / 2 + Complex.I * α + w)) z :=
      (hB_holo _ hre).comp z hshift
    exact (hnum.div hden (hB_ne _ hre)).neg.differentiableWithinAt
  have hlhs_an : AnalyticOnNhd ℂ lhs Ω := hlhs_diff.analyticOnNhd hΩ_open
  have hrhs_an : AnalyticOnNhd ℂ rhs Ω := (AB.laplace_holo hwt α).analyticOnNhd hΩ_open
  have hz0_mem : (1 : ℂ) ∈ Ω := by simp [Ω]
  have hev : lhs =ᶠ[𝓝 (1 : ℂ)] rhs := by
    have hopen2 : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem2 : (1 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re} := by norm_num
    filter_upwards [hopen2.mem_nhds hmem2] with z hz
    exact AB.abel_laplace_half_plane hhasSum α z hz
  have heq : Set.EqOn lhs rhs Ω :=
    hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hΩ_preconn hz0_mem hev
  intro z hz
  exact heq hz

/-- Meromorphic identity continuation: if `Lambda` is meromorphic everywhere (`HasLaurentOrderAt`),
`RHS` is holomorphic on `Re s > 1/2`, and `Lambda = RHS` on `Re s > 1`, then `Lambda = RHS`
everywhere on `Re s > 1/2` (no poles of `Lambda` can appear on `Re s > 1/2`). -/
lemma meromorphic_factor_continue_half_plane
    (Lambda RHS : ℂ → ℂ)
    (hmero : ∀ s₀ : ℂ, ∃ m : ℤ, HasLaurentOrderAt Lambda s₀ m)
    (hRHS_diff : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ RHS s)
    (heq_gt1 : ∀ s : ℂ, 1 < s.re → Lambda s = RHS s) :
    ∀ s : ℂ, 1 / 2 < s.re → Lambda s = RHS s := by
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  let S : Set ℂ := {s ∈ U | Lambda =ᶠ[𝓝 s] RHS}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    show 1 / 2 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : 1 / 2 < x.re := hx
    have hy' : 1 / 2 < y.re := hy
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * (1 / 2) < a * x.re := mul_lt_mul_of_pos_left hx' ha_pos
      have h2 : b * (1 / 2) ≤ b * y.re := mul_le_mul_of_nonneg_left (le_of_lt hy') hb
      linarith
  have hU_preconn : IsPreconnected U := hU_conv.isPreconnected
  have hRHS_diffOn : DifferentiableOn ℂ RHS U :=
    fun s hs => (hRHS_diff s hs).differentiableWithinAt
  have hRHS_anU : AnalyticOnNhd ℂ RHS U := hRHS_diffOn.analyticOnNhd hU_open
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hsU, hsEq⟩
    rcases mem_nhds_iff.mp hsEq with ⟨V, hVsub, hVopen, hsV⟩
    exact mem_nhds_iff.mpr ⟨U ∩ V, fun w ⟨hwU, hwV⟩ =>
      ⟨hwU, Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hVopen.mem_nhds hwV, fun z hz => hVsub hz⟩⟩,
      hU_open.inter hVopen, hsU, hsV⟩
  have hT_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ ⟨hs₀U, hs₀notS⟩
    by_contra hnot
    have hs₀_cl : s₀ ∈ closure S := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_contra hnone
      push Not at hnone
      apply hnot
      have hsub : U ∩ Metric.ball s₀ ε ⊆ U \ S := by
        intro w ⟨hwU, hwb⟩
        refine ⟨hwU, fun hwS => ?_⟩
        have hd := hnone w hwS
        rw [Metric.mem_ball, dist_comm] at hwb
        linarith
      exact mem_nhds_iff.mpr ⟨U ∩ Metric.ball s₀ ε, hsub, hU_open.inter Metric.isOpen_ball,
        hs₀U, Metric.mem_ball_self hε⟩
    rcases hmero s₀ with ⟨m, g, hg_an, hg0, hev, hval⟩
    have hg_nhds : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ g s := hg_an.eventually_analyticAt
    rw [eventually_nhdsWithin_iff] at hev
    have hcomb : ∀ᶠ s in 𝓝 s₀, s ∈ U ∧ AnalyticAt ℂ g s ∧
        (s ≠ s₀ → Lambda s = (s - s₀) ^ m * g s) :=
      Filter.Eventually.and (hU_open.mem_nhds hs₀U) (hg_nhds.and hev)
    rcases Metric.eventually_nhds_iff.mp hcomb with ⟨r, hr_pos, hr_prop⟩
    have hball_U : Metric.ball s₀ r ⊆ U := fun s hs => (hr_prop hs).1
    have hball_g : AnalyticOnNhd ℂ g (Metric.ball s₀ r) := fun s hs => (hr_prop hs).2.1
    have hball_RHS : AnalyticOnNhd ℂ RHS (Metric.ball s₀ r) := hRHS_anU.mono hball_U
    have hball_preconn : IsPreconnected (Metric.ball s₀ r) := (convex_ball s₀ r).isPreconnected
    rcases Metric.mem_closure_iff.mp hs₀_cl r hr_pos with ⟨s₁, hs₁S, hs₁d⟩
    have hs₁_ball : s₁ ∈ Metric.ball s₀ r := by rwa [Metric.mem_ball, dist_comm]
    have hopen_inter : IsOpen (Metric.ball s₀ r ∩ S) := Metric.isOpen_ball.inter hS_open
    rcases Metric.isOpen_iff.mp hopen_inter s₁ ⟨hs₁_ball, hs₁S⟩ with ⟨δ, hδ_pos, hδ_sub⟩
    have hex_s₂ : ∃ s₂ ∈ Metric.ball s₀ r ∩ S, s₂ ≠ s₀ := by
      by_cases h10 : s₁ = s₀
      · refine ⟨s₁ + ((δ / 2 : ℝ) : ℂ), hδ_sub ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
          linarith
        · rw [h10]
          intro heq
          have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
          have : δ / 2 = 0 := by exact_mod_cast this
          linarith
      · exact ⟨s₁, ⟨hs₁_ball, hs₁S⟩, h10⟩
    rcases hex_s₂ with ⟨s₂, ⟨hs₂_ball, hs₂S⟩, hs₂_ne⟩
    have hs₂_eq : Lambda =ᶠ[𝓝 s₂] RHS := hs₂S.2
    by_cases hm_neg : m < 0
    · set k : ℕ := (-m).toNat
      have hk_pos : 0 < k := by omega
      have hk_eq : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      have hev2 : (fun s => (s - s₀) ^ k * RHS s) =ᶠ[𝓝 s₂] g := by
        have hnhds_ne : ∀ᶠ s in 𝓝 s₂, s ∈ Metric.ball s₀ r ∧ s ≠ s₀ :=
          Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hs₂_ball) (isOpen_ne.mem_nhds hs₂_ne)
        filter_upwards [hnhds_ne, hs₂_eq] with s ⟨hsb, hsne⟩ hLR
        rw [← hLR, (hr_prop hsb).2.2 hsne]
        have hsub_ne : s - s₀ ≠ 0 := sub_ne_zero.mpr hsne
        rw [← mul_assoc, ← zpow_natCast, hk_eq, ← zpow_add₀ hsub_ne, neg_add_cancel, zpow_zero, one_mul]
      have hLHS_an : AnalyticOnNhd ℂ (fun s => (s - s₀) ^ k * RHS s) (Metric.ball s₀ r) := by
        intro s hs
        exact (((analyticAt_id.sub analyticAt_const).pow k).mul (hball_RHS s hs))
      have heq_ball := hLHS_an.eqOn_of_preconnected_of_eventuallyEq hball_g hball_preconn hs₂_ball hev2
      have h0 := heq_ball (Metric.mem_ball_self hr_pos)
      simp only [sub_self, zero_pow (Nat.ne_of_gt hk_pos), zero_mul] at h0
      exact hg0 h0.symm
    · push Not at hm_neg
      set k : ℕ := m.toNat
      have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg hm_neg
      have hev2 : (fun s => (s - s₀) ^ k * g s) =ᶠ[𝓝 s₂] RHS := by
        have hnhds_ne : ∀ᶠ s in 𝓝 s₂, s ∈ Metric.ball s₀ r ∧ s ≠ s₀ :=
          Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hs₂_ball) (isOpen_ne.mem_nhds hs₂_ne)
        filter_upwards [hnhds_ne, hs₂_eq] with s ⟨hsb, hsne⟩ hLR
        rw [← hLR, (hr_prop hsb).2.2 hsne, ← hk_eq, zpow_natCast]
      have hLHS_an : AnalyticOnNhd ℂ (fun s => (s - s₀) ^ k * g s) (Metric.ball s₀ r) := by
        intro s hs
        exact (((analyticAt_id.sub analyticAt_const).pow k).mul (hball_g s hs))
      have heq_ball := hLHS_an.eqOn_of_preconnected_of_eventuallyEq hball_RHS hball_preconn hs₂_ball hev2
      have hs₀S : s₀ ∈ S := by
        refine ⟨hs₀U, Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball s₀ r, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos), ?_⟩⟩
        intro s hs
        by_cases hss : s = s₀
        · subst hss
          rw [hval hm_neg]
          have := heq_ball (Metric.mem_ball_self hr_pos)
          simpa [sub_self] using this
        · rw [(hr_prop hs).2.2 hss, ← hk_eq, zpow_natCast]
          exact heq_ball hs
      exact hs₀notS hs₀S
  have h2U : (2 : ℂ) ∈ U := by
    change (1 / 2 : ℝ) < (2 : ℂ).re
    norm_num
  have h2_mem : (2 : ℂ) ∈ U ∩ S := by
    refine ⟨h2U, h2U, ?_⟩
    have hopen1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
    exact heq_gt1 s hs
  have hU_sub : U ⊆ S :=
    hU_preconn.subset_left_of_subset_union hS_open hT_open
      (Set.disjoint_iff_inter_eq_empty.mpr (by ext x; simp))
      (fun x hx => by by_cases hxS : x ∈ S; exact Or.inl hxS; exact Or.inr ⟨hx, hxS⟩)
      ⟨2, h2_mem⟩
  intro s hs
  exact (hU_sub hs).2.self_of_nhds

/-- Core assembly of Section 3.4 for a single irreducible constituent, proving the
retained-return trace identity, deriving `HasNoInvariants U` and `HasNoInvariants U_dual`,
proving omitted-factor unit properties from `local_euler_and_gamma_units`, continuing
`Λ = E_S * B` from `Re s > 1` to `Re s > 1/2` by the meromorphic identity theorem,
and applying the four unconditional AnalyticCore theorems. -/
theorem irreducible_constituent_entire_grh_of
    {H_K Γ_K Place : Type*} [Group H_K] [Group Γ_K] {d : ℕ}
    (I : IrreducibleConstituentInput H_K Γ_K Place d)
    (h_units :
      (∀ (n : ℕ) (q : ℝ) (α : Fin n → ℂ), 1 < q → (∀ j, ‖α j‖ = 1) →
        ∀ s : ℂ, 0 < s.re →
          DifferentiableAt ℂ (localEulerFactor q α) s ∧ localEulerFactor q α s ≠ 0) ∧
      (∀ (δ : ℕ), δ = 0 ∨ δ = 1 → ∀ s : ℂ, 0 < s.re →
        DifferentiableAt ℂ (fun z => gammaR (z + (δ : ℂ))) s ∧ gammaR (s + (δ : ℂ)) ≠ 0) ∧
      (∀ (m : ℤ) (s : ℂ), 0 < s.re →
        DifferentiableAt ℂ (fun z => gammaC (z + ((|m| : ℤ) : ℂ) / 2)) s ∧
          gammaC (s + ((|m| : ℤ) : ℂ) / 2) ≠ 0))
    (h_abel : ∀ (P : ℝ → ℂ) (z M : ℝ), 0 < z →
      IntegrableOn (fun X : ℝ => Real.exp (-z * X) • P X) (Set.Ioi 0) volume →
      (∀ X : ℝ, 0 ≤ X → (P X).re ≤ M * X) →
      ((z : ℂ) ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z * X) • P X).re ≤ M)
    (h_pole : ∀ (Lambda E B : ℂ → ℂ) (α M : ℝ) (m : ℤ),
      HasLaurentOrderAt Lambda (1 / 2 + Complex.I * α) m →
      AnalyticAt ℂ E (1 / 2 + Complex.I * α) →
      E (1 / 2 + Complex.I * α) ≠ 0 →
      (∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ B s) →
      (∀ s : ℂ, 1 / 2 < s.re → B s ≠ 0) →
      (∀ s : ℂ, 1 / 2 < s.re → Lambda s = E s * B s) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, 0 < z → z < δ →
        (-(deriv B (1 / 2 + Complex.I * α + z) / B (1 / 2 + Complex.I * α + z))).re ≤ M) →
      0 ≤ m)
    (h_jp : ∀ (Lambda A_num D_den : ℂ → ℂ) (C_theta : ℝ),
      Entire Lambda → Entire D_den → D_den 2 ≠ 0 →
      (∀ s : ℂ, D_den s ≠ 0 → Lambda s = A_num s / D_den s) → 0 ≤ C_theta →
      (∀ s : ℂ, Real.log (max 1 ‖A_num s‖) ≤ C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖)) →
      (∀ s : ℂ, Real.log (max 1 ‖D_den s‖) ≤ C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖)) →
      OrderAtMostOne Lambda) :
    (∀ (v : Place) (j : ℕ), I.retainedPlace v →
      I.cor23.traceCoeff v j = (I.psi v) ^ j * Matrix.trace (I.ρ.toFun (I.frobArith v)⁻¹ ^ j)) ∧
    (∀ s : ℂ, 1 / 2 < s.re → I.Lambda s = I.omittedFactors.eval s * I.B s) ∧
    Entire I.Lambda ∧
    OrderAtMostOne I.Lambda ∧
    NonvanishingOffCriticalLine I.Lambda := by
  have htrace : ∀ (v : Place) (j : ℕ), I.retainedPlace v →
      I.cor23.traceCoeff v j = (I.psi v) ^ j * Matrix.trace (I.ρ.toFun (I.frobArith v)⁻¹ ^ j) := by
    intro v j hv
    rw [I.cor23.traceCoeff_eq v j hv]
    rcases I.return_label_conj v hv with ⟨c, hc⟩
    have hc' : I.label (I.h_v v) = c⁻¹ * ((I.frobArith v)⁻¹)⁻¹ * c := by simpa using hc
    rw [(genuine_rep_trace_and_invariants_proof I.label I.ρ I.lam.toFun
      I.retainedPlace I.h_v I.psi).1 (I.h_v v) (I.frobArith v)⁻¹ c j hc',
      I.return_char_match v hv]
  have hnoU : HasNoInvariants ((I.ρ.dual.comp I.label).twist I.lam.toFun) :=
    (genuine_rep_trace_and_invariants_proof I.label I.ρ I.lam.toFun
      I.retainedPlace I.h_v I.psi).2.2.2 I.inv_hyp
  have hnoU_dual : HasNoInvariants ((I.ρ_dual.dual.comp I.label).twist I.lam_dual.toFun) :=
    (genuine_rep_trace_and_invariants_proof I.label I.ρ_dual I.lam_dual.toFun
      I.retainedPlace I.h_v I.psi_dual).2.2.2 I.inv_hyp_dual
  have hB_holo := I.cor23.B_holo hnoU
  have hB_ne := I.cor23.B_ne_zero hnoU
  have hB_dual_holo := I.cor23_dual.B_holo hnoU_dual
  have hB_dual_ne := I.cor23_dual.B_ne_zero hnoU_dual
  have hES_unit := omittedLocalFactors_unit_of I.omittedFactors h_units
  have hES_dual_unit := omittedLocalFactors_unit_of I.omittedFactors_dual h_units
  have hfactor_eq : ∀ s : ℂ, 1 / 2 < s.re → I.Lambda s = I.omittedFactors.eval s * I.B s :=
    meromorphic_factor_continue_half_plane I.Lambda (fun s => I.omittedFactors.eval s * I.B s)
      I.meromorphic
      (fun s hs => (hES_unit s (by linarith)).1.mul (hB_holo s hs))
      I.factor_eq_gt_one
  have hfactor_eq_dual : ∀ s : ℂ, 1 / 2 < s.re →
      I.Lambda_dual s = I.omittedFactors_dual.eval s * I.B_dual s :=
    meromorphic_factor_continue_half_plane I.Lambda_dual
      (fun s => I.omittedFactors_dual.eval s * I.B_dual s)
      I.meromorphic_dual
      (fun s hs => (hES_dual_unit s (by linarith)).1.mul (hB_dual_holo s hs))
      I.factor_eq_dual_gt_one
  have hright : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ I.Lambda s ∧ I.Lambda s ≠ 0 := by
    intro s hs
    have hpos : 0 < s.re := by linarith
    have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : I.Lambda =ᶠ[𝓝 s] fun w => I.omittedFactors.eval w * I.B w := by
      filter_upwards [hopen.mem_nhds hs] with w hw
      exact hfactor_eq w hw
    have hdiff : DifferentiableAt ℂ (fun w => I.omittedFactors.eval w * I.B w) s :=
      (hES_unit s hpos).1.mul (hB_holo s hs)
    refine ⟨hdiff.congr_of_eventuallyEq heq, ?_⟩
    rw [hfactor_eq s hs]
    exact mul_ne_zero (hES_unit s hpos).2 (hB_ne s hs)
  have hright_dual : ∀ s : ℂ, 1 / 2 < s.re →
      DifferentiableAt ℂ I.Lambda_dual s ∧ I.Lambda_dual s ≠ 0 := by
    intro s hs
    have hpos : 0 < s.re := by linarith
    have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : I.Lambda_dual =ᶠ[𝓝 s] fun w => I.omittedFactors_dual.eval w * I.B_dual w := by
      filter_upwards [hopen.mem_nhds hs] with w hw
      exact hfactor_eq_dual w hw
    have hdiff : DifferentiableAt ℂ (fun w => I.omittedFactors_dual.eval w * I.B_dual w) s :=
      (hES_dual_unit s hpos).1.mul (hB_dual_holo s hs)
    refine ⟨hdiff.congr_of_eventuallyEq heq, ?_⟩
    rw [hfactor_eq_dual s hs]
    exact mul_ne_zero (hES_dual_unit s hpos).2 (hB_dual_ne s hs)
  have hleft : ∀ s : ℂ, s.re < 1 / 2 → DifferentiableAt ℂ I.Lambda s ∧ I.Lambda s ≠ 0 := by
    intro s hs
    have hs1 : 1 / 2 < (1 - s).re := by simp; linarith
    have hd1 := hright_dual (1 - s) hs1
    have hcomp : DifferentiableAt ℂ (fun w => I.eps w * I.Lambda_dual (1 - w)) s :=
      (I.eps_entire s).mul (hd1.1.comp s ((differentiableAt_const 1).sub differentiableAt_id))
    have hfun : I.Lambda = fun w => I.eps w * I.Lambda_dual (1 - w) := funext I.func_eq
    refine ⟨hfun ▸ hcomp, ?_⟩
    rw [I.func_eq s]
    exact mul_ne_zero (I.eps_ne_zero s) hd1.2
  have hnonvan : NonvanishingOffCriticalLine I.Lambda := by
    intro s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact (hleft s hlt).2
    · exact (hright s hgt).2
  have hent : Entire I.Lambda := by
    intro s
    rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
    · exact (hleft s hlt).1
    · have hs_eq : s = 1 / 2 + Complex.I * s.im := by
        apply Complex.ext
        · simp [heq]
        · simp
      rw [hs_eq]
      set α : ℝ := s.im
      rcases I.meromorphic (1 / 2 + Complex.I * α) with ⟨m, hm⟩
      have hM_bound : ∀ X : ℝ, 0 ≤ X →
          (smoothedPrimeSum I.retainedPlace I.cor23.placeNorm I.cor23.traceCoeff α X).re ≤
            (I.cor23.C_T * Real.log (2 + |α|) + I.abel_bridge.C_init) * X := by
        intro X hX
        by_cases hX1 : 1 ≤ X
        · have h1 := I.cor23.re_P_bound_ge_one hnoU α X hX1
          have hadd : 0 ≤ I.abel_bridge.C_init * X := mul_nonneg I.abel_bridge.C_init_nonneg hX
          linarith
        · push Not at hX1
          have h2 := I.abel_bridge.re_P_bound_lt_one I.cor23.finite_places_below α X hX hX1
          have hlog : 0 ≤ Real.log (2 + |α|) := Real.log_nonneg (by linarith [abs_nonneg α])
          have hadd : 0 ≤ I.cor23.C_T * Real.log (2 + |α|) * X :=
            mul_nonneg (mul_nonneg I.cor23.C_T_nonneg hlog) hX
          linarith
      have hB_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, 0 < z → z < δ →
          (-(deriv I.B (1 / 2 + Complex.I * α + z) / I.B (1 / 2 + Complex.I * α + z))).re ≤
            I.cor23.C_T * Real.log (2 + |α|) + I.abel_bridge.C_init := by
        refine ⟨1, one_pos, ?_⟩
        intro z hz _
        have hab := abel_laplace_continue_to_right_half_plane hB_holo hB_ne
          I.cor23.euler_log_deriv_hasSum (I.cor23.weighted_sum_bound hnoU) I.abel_bridge α
          (z : ℂ) (by simpa using hz)
        rw [hab]
        have hconv : (fun X : ℝ => Complex.exp (-(z : ℂ) * (X : ℂ)) *
              smoothedPrimeSum I.retainedPlace I.cor23.placeNorm I.cor23.traceCoeff α X) =
            (fun X : ℝ => Real.exp (-z * X) •
              smoothedPrimeSum I.retainedPlace I.cor23.placeNorm I.cor23.traceCoeff α X) := by
          funext X
          rw [Complex.real_smul, Complex.ofReal_exp]
          congr 2
          push_cast; ring
        rw [hconv]
        exact h_abel (smoothedPrimeSum I.retainedPlace I.cor23.placeNorm I.cor23.traceCoeff α) z
          (I.cor23.C_T * Real.log (2 + |α|) + I.abel_bridge.C_init) hz
          (I.abel_bridge.integrable_exp_P (I.cor23.weighted_sum_bound hnoU) α z hz) hM_bound
      have hE_an : AnalyticAt ℂ I.omittedFactors.eval (1 / 2 + Complex.I * α) := by
        have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
        have hdiffOn : DifferentiableOn ℂ I.omittedFactors.eval {w : ℂ | 0 < w.re} :=
          fun w hw => (hES_unit w hw).1.differentiableWithinAt
        exact hdiffOn.analyticAt (hopen.mem_nhds (by norm_num))
      have hm_nonneg : 0 ≤ m := h_pole I.Lambda I.omittedFactors.eval I.B α
        (I.cor23.C_T * Real.log (2 + |α|) + I.abel_bridge.C_init) m hm
        hE_an (hES_unit _ (by norm_num)).2
        hB_holo hB_ne hfactor_eq hB_bound
      exact differentiableAt_of_hasLaurentOrderAt_nonneg hm hm_nonneg
    · exact (hright s hgt).1
  have hord : OrderAtMostOne I.Lambda :=
    h_jp I.Lambda I.A_num I.D_den I.C_theta hent I.D_entire I.D_at_two_ne_zero
      I.quot_eq I.C_theta_nonneg I.A_growth I.D_growth
  exact ⟨htrace, hfactor_eq, hent, hord, hnonvan⟩

theorem theorem_1_1_main_of
    {κ : Type*} [Fintype κ]
    (P : PureSemisimpleParameterInput κ)
    (D : DedekindERHInput P.LambdaZeta)
    (h_irred : ∀ i : κ,
      Entire (P.constituents i).Lambda ∧
      OrderAtMostOne (P.constituents i).Lambda ∧
      NonvanishingOffCriticalLine (P.constituents i).Lambda) :
    (∀ s : ℂ, P.LambdaR s = (P.LambdaZeta s) ^ P.e * P.normalizedQuotient s) ∧
    (∀ s : ℂ, P.LambdaZeta s ≠ 0 →
      P.LambdaR s / (P.LambdaZeta s) ^ P.e = P.normalizedQuotient s) ∧
    Entire P.normalizedQuotient ∧
    OrderAtMostOne P.normalizedQuotient ∧
    NonvanishingOffCriticalLine P.normalizedQuotient ∧
    OnlyEndpointPolesOfOrder P.LambdaR P.e := by
  have hQ_ent : Entire P.normalizedQuotient := by
    intro s
    have hfun : P.normalizedQuotient = ∏ i : κ, (P.constituents i).Lambda := by
      funext z
      simp [PureSemisimpleParameterInput.normalizedQuotient]
    rw [hfun]
    exact DifferentiableAt.finsetProd (fun i _ => (h_irred i).1 s)
  have hQ_ord : OrderAtMostOne P.normalizedQuotient :=
    orderAtMostOne_finset_prod Finset.univ (fun i => (P.constituents i).Lambda)
      (fun i _ => (h_irred i).2.1)
  have hQ_nv : NonvanishingOffCriticalLine P.normalizedQuotient := by
    intro s hs
    change (∏ i : κ, (P.constituents i).Lambda s) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (h_irred i).2.2 s hs)
  have hfun : P.LambdaR = fun s => (P.LambdaZeta s) ^ P.e * P.normalizedQuotient s :=
    funext P.product_eq
  refine ⟨P.product_eq, ?_, hQ_ent, hQ_ord, hQ_nv, ?_⟩
  · intro s hs
    rw [P.product_eq s]
    have hpow_ne : (P.LambdaZeta s) ^ P.e ≠ 0 := pow_ne_zero P.e hs
    exact mul_div_cancel_left₀ _ hpow_ne
  · refine ⟨?_, ?_, ?_⟩
    · intro s hs0 hs1
      rw [hfun]
      exact ((D.endpoint_poles.1 s hs0 hs1).pow P.e).mul (hQ_ent s)
    · rw [hfun]
      exact hasPoleOrderAt_pow_mul_entire D.endpoint_poles.2.1 hQ_ent
        (hQ_nv 0 (by norm_num))
    · rw [hfun]
      exact hasPoleOrderAt_pow_mul_entire D.endpoint_poles.2.2 hQ_ent
        (hQ_nv 1 (by norm_num))

theorem theorem_1_1_original_zeros_of
    {κ : Type*} [Fintype κ]
    (P : PureSemisimpleParameterInput κ)
    (D : DedekindERHInput P.LambdaZeta)
    (hQ_nv : NonvanishingOffCriticalLine P.normalizedQuotient) :
    NonvanishingOffCriticalLineAwayFromEndpoints P.LambdaR ∧
    (P.e = 0 → NonvanishingOffCriticalLine P.LambdaR) := by
  refine ⟨?_, ?_⟩
  · intro s hs hs0 hs1
    rw [P.product_eq s]
    exact mul_ne_zero (pow_ne_zero P.e (D.nonvanishing_off_line s hs hs0 hs1)) (hQ_nv s hs)
  · intro he0 s hs
    rw [P.product_eq s, he0, pow_zero, one_mul]
    exact hQ_nv s hs

theorem theorem_4_1_geometric_of
    {G_K ι_T ι_τ κ : Type*} [Group G_K]
    [Fintype ι_T] [DecidableEq ι_T] [Fintype ι_τ] [DecidableEq ι_τ] [Fintype κ]
    (T_rep : G_K →* Matrix ι_T ι_T ℂ) (hT : IsPotentiallyAbelian T_rep)
    (tau_twist : G_K →* Matrix ι_τ ι_τ ℂ) (htau : (Set.range tau_twist).Finite)
    (tateChar : G_K →* ℂˣ) (LambdaZeta : ℂ → ℂ) (n : ℤ)
    (corresp : IsPotentiallyAbelian (tensorMatrixHom T_rep tau_twist) →
      JohanssonAttachData tateChar LambdaZeta (tensorMatrixHom T_rep tau_twist) n κ)
    (D : DedekindERHInput LambdaZeta)
    (h_irred : ∀ (htwist_pa : IsPotentiallyAbelian (tensorMatrixHom T_rep tau_twist)) (i : κ),
      Entire ((corresp htwist_pa).weilParam.constituents i).Lambda ∧
      OrderAtMostOne ((corresp htwist_pa).weilParam.constituents i).Lambda ∧
      NonvanishingOffCriticalLine ((corresp htwist_pa).weilParam.constituents i).Lambda) :
    ∃ htwist_pa : IsPotentiallyAbelian (tensorMatrixHom T_rep tau_twist),
      let J := corresp htwist_pa
      let e : ℕ := if Even n then
        tateTwistedInvDim (tensorMatrixHom T_rep tau_twist) tateChar (n / 2) else 0
      J.weilParam.weight = -n ∧
      e = J.weilParam.e ∧
      (∀ s : ℂ, J.Lambda_r (s + (n : ℂ) / 2) =
        (LambdaZeta s) ^ e * J.weilParam.normalizedQuotient s) ∧
      (∀ s : ℂ, LambdaZeta s ≠ 0 →
        J.Lambda_r (s + (n : ℂ) / 2) / (LambdaZeta s) ^ e =
          J.weilParam.normalizedQuotient s) ∧
      Entire J.weilParam.normalizedQuotient ∧
      OrderAtMostOne J.weilParam.normalizedQuotient ∧
      NonvanishingOffCriticalLine J.weilParam.normalizedQuotient ∧
      OnlyEndpointPolesOfOrder (fun s => J.Lambda_r (s + (n : ℂ) / 2)) e ∧
      NonvanishingOffCriticalLineAwayFromEndpoints (fun s => J.Lambda_r (s + (n : ℂ) / 2)) := by
  have htau_pa : IsPotentiallyAbelian tau_twist :=
    (potentially_abelian_closure_proof.{_, 0, 0, 0, 0, 0, 0, _, 0, 0, 0} (G := G_K) (k := ℂ)).2.2.2.1
      tau_twist htau
  have htwist_pa : IsPotentiallyAbelian (tensorMatrixHom T_rep tau_twist) :=
    (potentially_abelian_closure_proof.{_, 0, _, _, 0, 0, 0, 0, 0, 0, 0} (G := G_K) (k := ℂ)).1
      T_rep tau_twist hT htau_pa
  refine ⟨htwist_pa, ?_⟩
  dsimp only
  set J := corresp htwist_pa
  have hwt : J.weilParam.weight = -n := by
    have hlog_pos : 0 < Real.log J.goodPrimeNorm := Real.log_pos J.goodPrimeNorm_gt_one
    have hq_pos : 0 < J.goodPrimeNorm := lt_trans zero_lt_one J.goodPrimeNorm_gt_one
    have hlog := congrArg Real.log J.modulus_match
    rw [Real.log_rpow hq_pos, Real.log_rpow hq_pos] at hlog
    have hexp_eq : (n : ℝ) / 2 = -(J.weilParam.weight : ℝ) / 2 :=
      mul_right_cancel₀ (ne_of_gt hlog_pos) hlog
    have hR : (J.weilParam.weight : ℝ) = -(n : ℝ) := by linarith
    exact_mod_cast hR
  have hshift_eq : ∀ s : ℂ, J.Lambda_r (s + (n : ℂ) / 2) = J.weilParam.LambdaR s := by
    intro s
    have h1 := J.shift_by_weight s
    rw [hwt] at h1
    simpa [sub_neg_eq_add, neg_div] using h1
  have he_eq : (if Even n then
      tateTwistedInvDim (tensorMatrixHom T_rep tau_twist) tateChar (n / 2) else 0) =
      J.weilParam.e := by
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      exact (J.even_inv_match hev).symm
    · simp only [hev, ↓reduceIte]
      symm
      by_contra hne
      have hpos : 0 < J.weilParam.e := Nat.pos_of_ne_zero hne
      rcases J.trivial_requires_int_half hpos with ⟨a, ha⟩
      rw [hwt] at ha
      apply hev
      refine ⟨-a, ?_⟩
      linarith
  have D' : DedekindERHInput J.weilParam.LambdaZeta := J.zeta_eq.symm ▸ D
  have hmain := theorem_1_1_main_of J.weilParam D' (h_irred htwist_pa)
  have hzeros := theorem_1_1_original_zeros_of J.weilParam D' hmain.2.2.2.2.1
  have hshift_fun : (fun s => J.Lambda_r (s + (n : ℂ) / 2)) = J.weilParam.LambdaR :=
    funext hshift_eq
  rw [he_eq]
  refine ⟨hwt, rfl, ?_, ?_, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, ?_, ?_⟩
  · intro s
    have hzeta : J.weilParam.LambdaZeta s = LambdaZeta s := congrFun J.zeta_eq s
    rw [hshift_eq s, ← hzeta]
    exact hmain.1 s
  · intro s hs
    have hzeta : J.weilParam.LambdaZeta s = LambdaZeta s := congrFun J.zeta_eq s
    have hs' : J.weilParam.LambdaZeta s ≠ 0 := by rw [hzeta]; exact hs
    rw [hshift_eq s, ← hzeta]
    exact hmain.2.1 s hs'
  · rw [hshift_fun]
    exact hmain.2.2.2.2.2
  · rw [hshift_fun]
    exact hzeros.1

theorem corollary_4_1_products_cm_and_diagonal_of
    {G_K ι_diag ι_subq ι_τ κ : Type*} [Group G_K]
    [Fintype ι_diag] [DecidableEq ι_diag]
    [Fintype ι_subq] [DecidableEq ι_subq]
    [Fintype ι_τ] [DecidableEq ι_τ] [Fintype κ]
    {g : ℕ}
    (T_cm : G_K →* Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ)
    (hcm : HasCommutingLineIdempotents T_cm)
    (T_diag : G_K →* Matrix ι_diag ι_diag ℂ)
    (hdiag : (Set.range T_diag).Finite ∨
      ∃ (r m : ℕ) (_ : NeZero m) (ζ : ℂ), Nonempty (DiagonalActionData T_diag r m ζ))
    (T_subq : G_K →* Matrix ι_subq ι_subq ℂ)
    (hsubq : IsEquivariantSubquotient (tensorMatrixHom T_cm T_diag) T_subq)
    (tau_twist : G_K →* Matrix ι_τ ι_τ ℂ)
    (htau : (Set.range tau_twist).Finite)
    (tateChar : G_K →* ℂˣ) (LambdaZeta : ℂ → ℂ) (n : ℤ)
    (corresp : IsPotentiallyAbelian (tensorMatrixHom T_subq tau_twist) →
      JohanssonAttachData tateChar LambdaZeta (tensorMatrixHom T_subq tau_twist) n κ)
    (D : DedekindERHInput LambdaZeta)
    (h_irred : ∀ (htwist_pa : IsPotentiallyAbelian (tensorMatrixHom T_subq tau_twist)) (i : κ),
      Entire ((corresp htwist_pa).weilParam.constituents i).Lambda ∧
      OrderAtMostOne ((corresp htwist_pa).weilParam.constituents i).Lambda ∧
      NonvanishingOffCriticalLine ((corresp htwist_pa).weilParam.constituents i).Lambda) :
    IsPotentiallyAbelian T_cm ∧
    IsPotentiallyAbelian T_diag ∧
    IsPotentiallyAbelian (tensorMatrixHom T_cm T_diag) ∧
    IsPotentiallyAbelian T_subq ∧
    ∃ htwist_pa : IsPotentiallyAbelian (tensorMatrixHom T_subq tau_twist),
      let J := corresp htwist_pa
      let e : ℕ := if Even n then
        tateTwistedInvDim (tensorMatrixHom T_subq tau_twist) tateChar (n / 2) else 0
      J.weilParam.weight = -n ∧
      e = J.weilParam.e ∧
      (∀ s : ℂ, J.Lambda_r (s + (n : ℂ) / 2) =
        (LambdaZeta s) ^ e * J.weilParam.normalizedQuotient s) ∧
      (∀ s : ℂ, LambdaZeta s ≠ 0 →
        J.Lambda_r (s + (n : ℂ) / 2) / (LambdaZeta s) ^ e =
          J.weilParam.normalizedQuotient s) ∧
      Entire J.weilParam.normalizedQuotient ∧
      OrderAtMostOne J.weilParam.normalizedQuotient ∧
      NonvanishingOffCriticalLine J.weilParam.normalizedQuotient ∧
      OnlyEndpointPolesOfOrder (fun s => J.Lambda_r (s + (n : ℂ) / 2)) e ∧
      NonvanishingOffCriticalLineAwayFromEndpoints (fun s => J.Lambda_r (s + (n : ℂ) / 2)) ∧
      (∀ u : ℂ, u.re ≠ ((n : ℝ) + 1) / 2 → u ≠ (n : ℂ) / 2 → u ≠ 1 + (n : ℂ) / 2 →
        J.Lambda_r u ≠ 0) := by
  have hcm_pa : IsPotentiallyAbelian T_cm :=
    (potentially_abelian_closure_proof.{_, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0} (G := G_K) (k := ℂ)).2.2.2.2.1
      T_cm hcm
  have hdiag_pa : IsPotentiallyAbelian T_diag := by
    rcases hdiag with hfin | ⟨r, m, hm_nz, ζ, ⟨DA⟩⟩
    · exact (potentially_abelian_closure_proof.{_, 0, 0, 0, 0, 0, 0, _, 0, 0, 0} (G := G_K) (k := ℂ)).2.2.2.1
        T_diag hfin
    · have htrace_eq : ∀ d : Fin r → ZMod m,
          Matrix.trace (DA.actD d) = diagPrimitiveCharSum ζ d := by
        intro d
        rw [DA.lefschetz_fixed_locus d]
        have hd := diagonal_hypersurface_primitive_trace_count_proof DA.hr DA.hm ζ DA.hζ d
        exact hd.1.trans hd.2
      exact (potentially_abelian_closure_proof.{_, 0, 0, 0, 0, 0, 0, 0, _, 0, 0} (G := G_K) (k := ℂ)).2.2.2.2.1
        T_diag (DA.charDecomp_from_trace htrace_eq)
  have hprod_pa : IsPotentiallyAbelian (tensorMatrixHom T_cm T_diag) :=
    (potentially_abelian_closure_proof.{_, 0, 0, _, 0, 0, 0, 0, 0, 0, 0} (G := G_K) (k := ℂ)).1
      T_cm T_diag hcm_pa hdiag_pa
  have hsubq_pa : IsPotentiallyAbelian T_subq :=
    (potentially_abelian_closure_proof.{_, 0, 0, 0, 0, 0, 0, 0, 0, _, _} (G := G_K) (k := ℂ)).2.2.2.2.2
      (tensorMatrixHom T_cm T_diag) T_subq hprod_pa hsubq
  rcases theorem_4_1_geometric_of T_subq hsubq_pa tau_twist htau tateChar LambdaZeta n
      corresp D h_irred with ⟨htwist_pa, h4⟩
  refine ⟨hcm_pa, hdiag_pa, hprod_pa, hsubq_pa, htwist_pa,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1,
    h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2, ?_⟩
  intro u hre hu0 hu1
  have hs := h4.2.2.2.2.2.2.2.2 (u - (n : ℂ) / 2)
  have hre' : (u - (n : ℂ) / 2).re ≠ 1 / 2 := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    intro heq; apply hre; linarith
  have h0' : u - (n : ℂ) / 2 ≠ 0 := sub_ne_zero.mpr hu0
  have h1' : u - (n : ℂ) / 2 ≠ 1 := by
    intro heq; apply hu1; linear_combination heq
  simpa [sub_add_cancel] using hs hre' h0' h1'

theorem corollary_4_2_fermat_septic_orbit_of
    {G_K ι_τ κ : Type*} [Group G_K]
    [Fintype ι_τ] [DecidableEq ι_τ] [Fintype κ]
    (F : FermatSepticOrbitData G_K)
    (tau_twist : G_K →* Matrix ι_τ ι_τ ℂ) (htau : (Set.range tau_twist).Finite)
    (tateChar : G_K →* ℂˣ) (LambdaZeta : ℂ → ℂ)
    (corresp : IsPotentiallyAbelian (tensorMatrixHom F.T_septic tau_twist) →
      JohanssonAttachData tateChar LambdaZeta (tensorMatrixHom F.T_septic tau_twist) 1 κ)
    (D : DedekindERHInput LambdaZeta)
    (h_irred : ∀ (htwist_pa : IsPotentiallyAbelian (tensorMatrixHom F.T_septic tau_twist)) (i : κ),
      Entire ((corresp htwist_pa).weilParam.constituents i).Lambda ∧
      OrderAtMostOne ((corresp htwist_pa).weilParam.constituents i).Lambda ∧
      NonvanishingOffCriticalLine ((corresp htwist_pa).weilParam.constituents i).Lambda)
    (h_trans : ∀ (f : ℂ → ℂ) (c : ℂ), OrderAtMostOne f → OrderAtMostOne (fun s => f (s + c))) :
    (∀ (g : G_K) (a b : ℕ), a + b ≤ 4 →
      ((F.ξ ^ (((F.π_7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7)).val) = F.ξ ^ (1 : ℕ) ∧
        F.ξ ^ (((F.π_7 g : ZMod 7) * (((b : ℤ) - 6 : ℤ) : ZMod 7)).val) = F.ξ ^ (1 : ℕ)) ↔
        a = b ∧ a ≤ 2 ∧ (F.π_7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7) = 1)) ∧
    (∀ g : G_K, F.hodgeJump g = septicJump (F.π_7 g)) ∧
    (∃ htwist_pa : IsPotentiallyAbelian (tensorMatrixHom F.T_septic tau_twist),
      let J := corresp htwist_pa
      J.weilParam.e = 0 ∧
      (∀ s : ℂ, J.Lambda_r (s + 1 / 2) = J.weilParam.normalizedQuotient s) ∧
      Entire J.Lambda_r ∧
      OrderAtMostOne J.Lambda_r ∧
      (∀ u : ℂ, u.re ≠ 1 → J.Lambda_r u ≠ 0)) ∧
    ¬ IsQuadraticGenerated F.hodgeJump ∧
    (∀ {G_fin : Type*} [Group G_fin] (q : G_K →* G_fin) (π_fin : G_fin →* (ZMod 7)ˣ),
      (∀ g : G_K, π_fin (q g) = F.π_7 g) →
      ¬ IsQuadraticGenerated (fun x : G_fin => septicJump (π_fin x))) := by
  have hpow_iff : ∀ x : ZMod 7, F.ξ ^ x.val = F.ξ ^ (1 : ℕ) ↔ x = 1 := by
    intro x
    constructor
    · intro hpow
      have hval : x.val = 1 :=
        F.hξ.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr x.val_lt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by norm_num : 1 < 7)))
          hpow
      have hx1 : (x.val : ZMod 7) = (1 : ZMod 7) := by rw [hval]; rfl
      simpa [ZMod.natCast_zmod_val] using hx1
    · intro hx; rw [hx]; rfl
  have hmod_b : ∀ b : ℕ, (((b : ℤ) - 6 : ℤ) : ZMod 7) = ((b + 1 : ℕ) : ZMod 7) := by
    intro b
    have h7 := fermat_septic_jump_values_proof.2.1 ((b : ℤ) + 1)
    have hsub : ((b : ℤ) + 1) - 7 = (b : ℤ) - 6 := by ring
    rw [hsub] at h7
    simpa [Nat.cast_add, Nat.cast_one] using h7
  have hdiag_red : ∀ (g : G_K) (a b : ℕ), a + b ≤ 4 →
      ((F.ξ ^ (((F.π_7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7)).val) = F.ξ ^ (1 : ℕ) ∧
        F.ξ ^ (((F.π_7 g : ZMod 7) * (((b : ℤ) - 6 : ℤ) : ZMod 7)).val) = F.ξ ^ (1 : ℕ)) ↔
        a = b ∧ a ≤ 2 ∧ (F.π_7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7) = 1) := by
    intro g a b hab
    rw [hpow_iff, hpow_iff, hmod_b b]
    constructor
    · rintro ⟨ha, hb⟩
      have hmul_eq : (F.π_7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7) =
          (F.π_7 g : ZMod 7) * ((b + 1 : ℕ) : ZMod 7) := ha.trans hb.symm
      have hunit : ((a + 1 : ℕ) : ZMod 7) = ((b + 1 : ℕ) : ZMod 7) := by
        have h1 := congrArg (fun z : ZMod 7 => ((F.π_7 g)⁻¹ : (ZMod 7)ˣ) * z) hmul_eq
        simpa [← mul_assoc, ← Units.val_mul] using h1
      have hva : ((a + 1 : ℕ) : ZMod 7).val = a + 1 := ZMod.val_natCast_of_lt (by omega)
      have hvb : ((b + 1 : ℕ) : ZMod 7).val = b + 1 := ZMod.val_natCast_of_lt (by omega)
      have hab_eq : a = b := by
        have := congrArg ZMod.val hunit
        rw [hva, hvb] at this
        omega
      exact ⟨hab_eq, by omega, ha⟩
    · rintro ⟨rfl, _, ha⟩
      exact ⟨ha, ha⟩
  have hjump : ∀ g : G_K, F.hodgeJump g = septicJump (F.π_7 g) := by
    intro g
    rcases F.scholze_comparison g with ⟨h01, hiff⟩
    unfold septicJump
    have hcond :
        (∃ a b : ℕ, a + b ≤ 4 ∧
          F.ξ ^ (((F.π_7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7)).val) = F.ξ ^ (1 : ℕ) ∧
          F.ξ ^ (((F.π_7 g : ZMod 7) * (((b : ℤ) - 6 : ℤ) : ZMod 7)).val) = F.ξ ^ (1 : ℕ)) ↔
        (∃ i : Fin 3, (F.π_7 g : ZMod 7) * ((i.val + 1 : ℕ) : ZMod 7) = 1) := by
      constructor
      · rintro ⟨a, b, hab, h1, h2⟩
        rcases (hdiag_red g a b hab).mp ⟨h1, h2⟩ with ⟨_, ha2, ha1⟩
        exact ⟨⟨a, by omega⟩, ha1⟩
      · rintro ⟨i, hi⟩
        have hsum : i.val + i.val ≤ 4 := by omega
        have hpair := (hdiag_red g i.val i.val hsum).mpr ⟨rfl, by omega, hi⟩
        exact ⟨i.val, i.val, hsum, hpair.1, hpair.2⟩
    by_cases hc : ∃ i : Fin 3, (F.π_7 g : ZMod 7) * ((i.val + 1 : ℕ) : ZMod 7) = 1
    · simp only [hc, ↓reduceIte]
      exact hiff.mpr (hcond.mpr hc)
    · simp only [hc, ↓reduceIte]
      rcases h01 with h0 | h1
      · exact h0
      · exact absurd (hcond.mp (hiff.mp h1)) hc
  have hker_fi : F.π_7.ker.FiniteIndex := by
    let f : G_K ⧸ F.π_7.ker → (ZMod 7)ˣ :=
      Quotient.lift F.π_7 (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ F.π_7.ker := QuotientGroup.eq.mp (Quotient.sound hrel)
        have h1 : F.π_7 (g₁⁻¹ * g₂) = 1 := hmem
        have h2 : F.π_7 g₁ * F.π_7 (g₁⁻¹ * g₂) = F.π_7 g₁ := by rw [h1, mul_one]
        rw [← map_mul, mul_inv_cancel_left] at h2
        exact h2.symm)
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      refine QuotientGroup.induction_on q₁ (fun g₁ => ?_) q₂ hq
      intro q₂ hq
      refine QuotientGroup.induction_on q₂ (fun g₂ => ?_) hq
      intro hq
      change F.π_7 g₁ = F.π_7 g₂ at hq
      apply QuotientGroup.eq.mpr
      change F.π_7 (g₁⁻¹ * g₂) = 1
      rw [map_mul, ← hq, ← map_mul, inv_mul_cancel, map_one]
    have : Finite (G_K ⧸ F.π_7.ker) := Finite.of_injective f hf_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hT_pa : IsPotentiallyAbelian F.T_septic :=
    ⟨F.π_7.ker, hker_fi, F.P_basis, F.charLines, F.splits_over_cyclotomic⟩
  rcases theorem_4_1_geometric_of F.T_septic hT_pa tau_twist htau tateChar LambdaZeta 1
      corresp D h_irred with ⟨htwist_pa, h4⟩
  have hnot_even : ¬ Even (1 : ℤ) := Int.not_even_one
  simp only [hnot_even, ↓reduceIte, Int.cast_one] at h4
  have he0 : (corresp htwist_pa).weilParam.e = 0 := h4.2.1.symm
  have hEq : ∀ s : ℂ, (corresp htwist_pa).Lambda_r (s + 1 / 2) =
      (corresp htwist_pa).weilParam.normalizedQuotient s := by
    intro s
    simpa [pow_zero, one_mul] using h4.2.2.1 s
  have hfun : (corresp htwist_pa).Lambda_r =
      fun z => (corresp htwist_pa).weilParam.normalizedQuotient (z - 1 / 2) := by
    funext z
    have := hEq (z - 1 / 2)
    simpa [sub_add_cancel] using this
  have hobs_GK : ¬ IsQuadraticGenerated F.hodgeJump := by
    rw [funext hjump]
    exact fermat_septic_beyond_imaginary_quadratic_proof F.π_7 F.π_7_surj
  refine ⟨hdiag_red, hjump, ⟨htwist_pa, he0, hEq, ?_, ?_, ?_⟩, hobs_GK, ?_⟩
  · intro u
    rw [hfun]
    exact DifferentiableAt.comp
      (g := (corresp htwist_pa).weilParam.normalizedQuotient)
      (f := fun z : ℂ => z - 1 / 2) u
      (h4.2.2.2.2.1 (u - 1 / 2))
      (differentiableAt_id.sub (differentiableAt_const _))
  · rw [hfun]
    simpa [sub_eq_add_neg] using
      h_trans (corresp htwist_pa).weilParam.normalizedQuotient (-(1 / 2 : ℂ)) h4.2.2.2.2.2.1
  · intro u hu
    rw [hfun]
    apply h4.2.2.2.2.2.2.1
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    intro heq
    apply hu
    linarith
  · intro G_fin _ q π_fin hfac
    have hsurj_fin : Function.Surjective π_fin := by
      intro a
      rcases F.π_7_surj a with ⟨g, hg⟩
      exact ⟨q g, by rw [hfac g, hg]⟩
    exact fermat_septic_beyond_imaginary_quadratic_proof π_fin hsurj_fin

end GrhAlgebraicWeil
