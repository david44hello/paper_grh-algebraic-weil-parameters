-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrhAlgebraicWeil.Defs.Basic
public import GrhAlgebraicWeil.Defs.Inputs
public import GrhAlgebraicWeil.Defs.Geometry
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace GrhAlgebraicWeil

open scoped BigOperators
open MeasureTheory

/-! ## Section 2: CM Polarization, Centralizer Dimension, CM-Type Span, Return Algebra, and Proposition 2.1 -/

theorem cm_trace_form_self_adjoint_and_galois_average_proof
    {B R G : Type*} [CommRing B] [AddCommMonoid R] [Fintype G]
    (conj : B →+* B) (hconj_invol : ∀ x, conj (conj x) = x)
    (tr : B →+ R)
    (β : B)
    (act : G → B → B)
    (hact_comm : ∀ (σ : G) (e x : B), conj e = e → act σ (e * x) = e * act σ x) :
    let form0 : B → B → R := fun x y => tr (β * x * conj y)
    let avgForm : B → B → R := fun x y => ∑ σ : G, form0 (act σ x) (act σ y)
    (∀ b x y : B, form0 (b * x) y = form0 x (conj b * y)) ∧
    (∀ e x y : B, conj e = e → avgForm (e * x) y = avgForm x (e * y)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro b x y
    congr 1
    rw [map_mul, hconj_invol]
    ring
  · intro e x y he
    apply Finset.sum_congr rfl
    intro σ _
    rw [hact_comm σ e x he, hact_comm σ e y he]
    congr 1
    rw [map_mul, he]
    ring

/-- The `ℝ`-linear equivalence between `complexPlaneCentralizer g` and `Fin g → ℂ`
sending `f ↦ (fun i => f.1 i 1)` with inverse `c ↦ (fun i => leftMul (c i))`. -/
private def complexPlaneCentralizerEquiv (g : ℕ) :
    complexPlaneCentralizer g ≃ₗ[ℝ] (Fin g → ℂ) where
  toFun f i := f.1 i 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c :=
    ⟨fun i =>
      { toFun := fun z => c i * z
        map_add' := fun x y => mul_add (c i) x y
        map_smul' := fun r z => by
          change c i * (r • z) = r • (c i * z)
          rw [Algebra.mul_smul_comm] },
      fun i z => by
        change c i * (Complex.I * z) = Complex.I * (c i * z)
        ring⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro z
    have hz : z = (z.re • (1 : ℂ)) + (z.im • Complex.I) := by
      apply Complex.ext <;> simp
    have h1 : f.1 i (z.re • (1 : ℂ)) = (z.re : ℂ) * f.1 i 1 := by
      rw [map_smul, Complex.real_smul]
    have hI : f.1 i (z.im • Complex.I) = (z.im : ℂ) * (Complex.I * f.1 i 1) := by
      rw [map_smul, Complex.real_smul]
      congr 1
      have hcomm := f.2 i 1
      simpa [mul_one] using hcomm
    calc f.1 i 1 * z
        = f.1 i 1 * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
            congr 1; apply Complex.ext <;> simp
      _ = (z.re : ℂ) * f.1 i 1 + (z.im : ℂ) * (Complex.I * f.1 i 1) := by ring
      _ = f.1 i (z.re • (1 : ℂ)) + f.1 i (z.im • Complex.I) := by rw [h1, hI]
      _ = f.1 i ((z.re • (1 : ℂ)) + (z.im • Complex.I)) := (map_add _ _ _).symm
      _ = f.1 i z := by rw [← hz]
  right_inv c := by
    funext i
    change c i * 1 = c i
    exact mul_one (c i)

theorem centralizer_dim_le_two_g_proof (g : ℕ)
    (B : Subalgebra ℝ (Fin g → Module.End ℝ ℂ))
    (hB_le : B ≤ complexPlaneCentralizer g)
    (hdim : Module.finrank ℝ B = 2 * g) :
    Module.finrank ℝ (complexPlaneCentralizer g) = 2 * g ∧ B = complexPlaneCentralizer g := by
  have hC : Module.finrank ℝ ℂ = 2 := by
    have h1 := LinearEquiv.finrank_eq Complex.equivRealProdCLM.toLinearEquiv
    rw [Module.finrank_prod, Module.finrank_self] at h1
    exact h1
  have hfull : Module.finrank ℝ (complexPlaneCentralizer g) = 2 * g := by
    rw [LinearEquiv.finrank_eq (complexPlaneCentralizerEquiv g),
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      hC, smul_eq_mul, mul_comm]
  refine ⟨hfull, ?_⟩
  have hsub_le : Subalgebra.toSubmodule B ≤ Subalgebra.toSubmodule (complexPlaneCentralizer g) :=
    hB_le
  have : FiniteDimensional ℝ (complexPlaneCentralizer g) :=
    Module.Finite.equiv (complexPlaneCentralizerEquiv g).symm
  have hsub_eq : Subalgebra.toSubmodule B = Subalgebra.toSubmodule (complexPlaneCentralizer g) := by
    apply Submodule.eq_of_le_of_finrank_eq hsub_le
    change Module.finrank ℝ B = Module.finrank ℝ (complexPlaneCentralizer g)
    rw [hfull]
    exact hdim
  ext x
  exact SetLike.ext_iff.mp hsub_eq x

theorem cm_type_difference_span_proof {g : ℕ} (w : ℤ) (a b : Fin g → ℤ)
    (hwt : ∀ i : Fin g, a i + b i = w) :
    let Φ₀_a : Fin g → ℤ := fun _ => 1
    let Φ₀_b : Fin g → ℤ := fun _ => 0
    let Φ_a : Fin g → Fin g → ℤ := fun k i => if i = k then 0 else 1
    let Φ_b : Fin g → Fin g → ℤ := fun k i => if i = k then 1 else 0
    (∀ i : Fin g, a i = w * Φ₀_a i + ∑ k : Fin g, b k * (Φ_a k i - Φ₀_a i)) ∧
    (∀ i : Fin g, b i = w * Φ₀_b i + ∑ k : Fin g, b k * (Φ_b k i - Φ₀_b i)) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro i
    have hsum : ∑ k : Fin g, b k * ((if i = k then (0 : ℤ) else 1) - 1) = -b i := by
      have hite : ∀ k : Fin g,
          b k * ((if i = k then (0 : ℤ) else 1) - 1) = if k = i then -b i else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp
        · have hik : i ≠ k := Ne.symm hki
          simp [hki, hik]
      simp_rw [hite]
      simp
    rw [hsum]
    have hi := hwt i
    linarith
  · intro i
    have hsum : ∑ k : Fin g, b k * ((if i = k then (1 : ℤ) else 0) - 0) = b i := by
      have hite : ∀ k : Fin g,
          b k * ((if i = k then (1 : ℤ) else 0) - 0) = if k = i then b i else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp
        · have hik : i ≠ k := Ne.symm hki
          simp [hki, hik]
      simp_rw [hite]
      simp
    rw [hsum]
    ring

theorem return_elem_mem_HK_and_conjugacy_proof
    {H Γ : Type*} [Group H] [Group Γ]
    (S : GroupSurjection H Γ) (h_p xL : H) (x : Γ) (f : ℕ)
    (hx : S.label xL = x)
    (hcyc : (S.label h_p) ^ f • (x : CosetSpace S.Γ_K) = (x : CosetSpace S.Γ_K)) :
    returnElem h_p f xL ∈ S.H_K ∧
    (∀ u ∈ S.H_K, returnElem h_p f (xL * u) = u⁻¹ * returnElem h_p f xL * u) ∧
    (∀ j : ℕ, (returnElem h_p f xL) ^ j = returnElem h_p (f * j) xL) := by
  refine ⟨?_, ?_, ?_⟩
  · change S.label (xL⁻¹ * h_p ^ f * xL) ∈ S.Γ_K
    rw [map_mul, map_mul, map_inv, map_pow, hx]
    have hq : ((x : CosetSpace S.Γ_K)) =
        (((S.label h_p) ^ f * x : Γ) : CosetSpace S.Γ_K) := hcyc.symm
    rw [QuotientGroup.eq] at hq
    simpa [mul_assoc] using hq
  · intro u _
    simp [returnElem, mul_inv_rev, mul_assoc]
  · intro j
    induction j with
    | zero => simp [returnElem]
    | succ j ih =>
      rw [pow_succ, ih]
      simp [returnElem, pow_add, mul_assoc, Nat.mul_succ]

theorem proposition_2_1_model_proof
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι α : Type*} [Fintype ι]
    {psiHecke : α → Place → ℂ}
    (M : GoelRMProp21Input H Γ Prime Place Ω ν ι)
    (retainedPlace : Place → Prop)
    (hret : ∀ p ω t, M.retainedPrime p → ω ∈ M.goodEvent p → retainedPlace (M.cyclePlace p ω t))
    (S : SchappacherCMInput M.surj.Γ_K Place retainedPlace ι α M.psi psiHecke)
    (hfrob : ∀ v : Place, S.frobArith v = M.frobArith v) :
    ∃ lamHecke : α → ContinuousUnitaryChar M.surj.H_K,
      ∀ (p : Prime), M.retainedPrime p →
        ∀ᵐ ω ∂ν,
          ∀ (x : Γ) (xL : H) (j : ℕ),
            M.surj.label xL = x →
            let t : CosetSpace M.surj.Γ_K := (x : CosetSpace M.surj.Γ_K)
            let f : ℕ := M.cycleLen p ω t
            let v : Place := M.cyclePlace p ω t
            IsExactCycleLen (M.surj.label (M.h_p p ω)) t f ∧
            M.placeNorm v = (M.primeNorm p) ^ f ∧
            (∃ hmem : returnElem (M.h_p p ω) f xL ∈ M.surj.H_K,
              (∃ c : M.surj.Γ_K,
                (⟨M.surj.label (returnElem (M.h_p p ω) f xL), hmem⟩ : M.surj.Γ_K) =
                  c⁻¹ * M.frobArith v * c) ∧
              (∀ i : ι,
                (M.lam i).toFun (⟨returnElem (M.h_p p ω) f xL, hmem⟩ ^ j) = (M.psi i v) ^ j) ∧
              (∀ a : α,
                (lamHecke a).toFun (⟨returnElem (M.h_p p ω) f xL, hmem⟩ ^ j) = (psiHecke a v) ^ j)) := by
  let labelHK : M.surj.H_K →* M.surj.Γ_K :=
    { toFun := fun h => ⟨M.surj.label h.1, h.2⟩
      map_one' := Subtype.ext (map_one M.surj.label)
      map_mul' := fun x y => Subtype.ext (map_mul M.surj.label x.1 y.1) }
  have hcont_labelHK : Continuous labelHK :=
    Continuous.subtype_mk (M.continuous_label.comp continuous_subtype_val) _
  let lamHecke : α → ContinuousUnitaryChar M.surj.H_K := fun a =>
    { toFun :=
        { toFun := fun h =>
            (S.eps a).toFun (labelHK h)⁻¹ * ∏ i : ι, ((M.lam i).toFun h) ^ (S.exp a i)
          map_one' := by simp
          map_mul' := fun x y => by
            have heps : (S.eps a).toFun (labelHK (x * y))⁻¹ =
                (S.eps a).toFun (labelHK x)⁻¹ * (S.eps a).toFun (labelHK y)⁻¹ := by
              rw [map_mul, mul_inv_rev, map_mul, mul_comm]
            rw [heps]
            have hprod : ∏ i : ι, ((M.lam i).toFun (x * y)) ^ (S.exp a i) =
                (∏ i : ι, ((M.lam i).toFun x) ^ (S.exp a i)) *
                (∏ i : ι, ((M.lam i).toFun y) ^ (S.exp a i)) := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl
              intro i _
              rw [map_mul, mul_zpow]
            rw [hprod]
            ring }
      norm_eq_one := fun h => by
        change ‖(S.eps a).toFun (labelHK h)⁻¹ * ∏ i : ι, ((M.lam i).toFun h) ^ (S.exp a i)‖ = 1
        rw [norm_mul, (S.eps a).norm_eq_one, one_mul, norm_prod]
        apply Finset.prod_eq_one
        intro i _
        rw [norm_zpow, (M.lam i).norm_eq_one, one_zpow]
      continuous_toFun := by
        change Continuous (fun h : M.surj.H_K =>
          (S.eps a).toFun (labelHK h)⁻¹ * ∏ i : ι, ((M.lam i).toFun h) ^ (S.exp a i))
        have hcont_eps : Continuous (fun h : M.surj.H_K => (S.eps a).toFun (labelHK h)⁻¹) :=
          (continuous_of_discreteTopology (f := fun g : M.surj.Γ_K => (S.eps a).toFun g⁻¹)).comp
            hcont_labelHK
        have hcont_prod : Continuous (fun h : M.surj.H_K =>
            ∏ i : ι, ((M.lam i).toFun h) ^ (S.exp a i)) := by
          apply continuous_finsetProd
          intro i _
          have hne : ∀ h : M.surj.H_K, (M.lam i).toFun h ≠ 0 := by
            intro h h0
            have hn := (M.lam i).norm_eq_one h
            rw [h0, norm_zero] at hn
            norm_num at hn
          exact Continuous.zpow₀ (M.lam i).continuous_toFun (S.exp a i) (fun h => Or.inl (hne h))
        exact hcont_eps.mul hcont_prod }
  refine ⟨lamHecke, ?_⟩
  intro p hp
  filter_upwards [M.goodEvent_ae p hp] with ω hω
  intro x xL j hx
  dsimp only
  have hexact := M.cycleLen_exact p ω (x : CosetSpace M.surj.Γ_K) hp hω
  refine ⟨hexact, M.norm_match p ω (x : CosetSpace M.surj.Γ_K) hp hω, ?_⟩
  have hmem : returnElem (M.h_p p ω) (M.cycleLen p ω (x : CosetSpace M.surj.Γ_K)) xL ∈ M.surj.H_K :=
    (return_elem_mem_HK_and_conjugacy_proof M.surj (M.h_p p ω) xL x
      (M.cycleLen p ω (x : CosetSpace M.surj.Γ_K)) hx hexact.2.1).1
  have hconj := M.label_conj_match p ω x xL hp hω hx hmem
  refine ⟨hmem, hconj, ?_, ?_⟩
  · intro i
    rw [map_pow, M.eigenvalue_match p ω x xL i hp hω hx hmem]
  · intro a
    rw [map_pow]
    congr 1
    change (S.eps a).toFun (labelHK ⟨returnElem (M.h_p p ω) _ xL, hmem⟩)⁻¹ *
        ∏ i : ι, ((M.lam i).toFun ⟨returnElem (M.h_p p ω) _ xL, hmem⟩) ^ (S.exp a i) =
      psiHecke a (M.cyclePlace p ω (x : CosetSpace M.surj.Γ_K))
    rcases hconj with ⟨c, hc⟩
    have hlbl_conj : labelHK ⟨returnElem (M.h_p p ω) (M.cycleLen p ω (x : CosetSpace M.surj.Γ_K)) xL, hmem⟩ =
        c⁻¹ * S.frobArith (M.cyclePlace p ω (x : CosetSpace M.surj.Γ_K)) * c := by
      rw [hfrob]
      exact hc
    have heps_inv : (S.eps a).toFun
        (labelHK ⟨returnElem (M.h_p p ω) (M.cycleLen p ω (x : CosetSpace M.surj.Γ_K)) xL, hmem⟩)⁻¹ =
        (S.eps a).toFun (S.frobArith (M.cyclePlace p ω (x : CosetSpace M.surj.Γ_K)))⁻¹ := by
      rw [hlbl_conj]
      have hinv : (c⁻¹ * S.frobArith (M.cyclePlace p ω (x : CosetSpace M.surj.Γ_K)) * c)⁻¹ =
          c⁻¹ * (S.frobArith (M.cyclePlace p ω (x : CosetSpace M.surj.Γ_K)))⁻¹ * c := by
        simp [mul_inv_rev, mul_assoc]
      rw [hinv, map_mul, map_mul, map_inv]
      have hc_ne : (S.eps a).toFun c ≠ 0 := by
        intro h0
        have := (S.eps a).norm_eq_one c
        rw [h0, norm_zero] at this
        norm_num at this
      calc ((S.eps a).toFun c)⁻¹ * (S.eps a).toFun (S.frobArith _)⁻¹ * (S.eps a).toFun c
          = ((S.eps a).toFun c)⁻¹ * (S.eps a).toFun c * (S.eps a).toFun (S.frobArith _)⁻¹ := by ring
        _ = (S.eps a).toFun (S.frobArith _)⁻¹ := by rw [inv_mul_cancel₀ hc_ne, one_mul]
    rw [heps_inv, S.factorization a _ (hret p ω _ hp hω)]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [M.eigenvalue_match p ω x xL i hp hω hx hmem]

theorem proposition_2_1_from_cm_marking_proof
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι α : Type*} [Fintype ι]
    {psiHecke : α → Place → ℂ}
    (CM : ι → CMMarkingData)
    (goelRMConstruct : (∀ i : ι, CMMarkingVerified (CM i)) →
      GoelRMProp21Input H Γ Prime Place Ω ν ι)
    (retainedPlace : Place → Prop)
    (hret : ∀ h_cm, ∀ p ω t,
      (goelRMConstruct h_cm).retainedPrime p →
      ω ∈ (goelRMConstruct h_cm).goodEvent p →
      retainedPlace ((goelRMConstruct h_cm).cyclePlace p ω t))
    (S : ∀ h_cm, SchappacherCMInput (goelRMConstruct h_cm).surj.Γ_K Place retainedPlace ι α
      (goelRMConstruct h_cm).psi psiHecke)
    (hfrob : ∀ h_cm v, (S h_cm).frobArith v = (goelRMConstruct h_cm).frobArith v) :
    ∃ h_cm : (∀ i : ι, CMMarkingVerified (CM i)),
      let M := goelRMConstruct h_cm
      ∃ lamHecke : α → ContinuousUnitaryChar M.surj.H_K,
        ∀ (p : Prime), M.retainedPrime p →
          ∀ᵐ ω ∂ν,
            ∀ (x : Γ) (xL : H) (j : ℕ),
              M.surj.label xL = x →
              let t : CosetSpace M.surj.Γ_K := (x : CosetSpace M.surj.Γ_K)
              let f : ℕ := M.cycleLen p ω t
              let v : Place := M.cyclePlace p ω t
              IsExactCycleLen (M.surj.label (M.h_p p ω)) t f ∧
              M.placeNorm v = (M.primeNorm p) ^ f ∧
              (∃ hmem : returnElem (M.h_p p ω) f xL ∈ M.surj.H_K,
                (∃ c : M.surj.Γ_K,
                  (⟨M.surj.label (returnElem (M.h_p p ω) f xL), hmem⟩ : M.surj.Γ_K) =
                    c⁻¹ * M.frobArith v * c) ∧
                (∀ i : ι,
                  (M.lam i).toFun (⟨returnElem (M.h_p p ω) f xL, hmem⟩ ^ j) = (M.psi i v) ^ j) ∧
                (∀ a : α,
                  (lamHecke a).toFun (⟨returnElem (M.h_p p ω) f xL, hmem⟩ ^ j) = (psiHecke a v) ^ j)) := by
  have h_cm : ∀ i : ι, CMMarkingVerified (CM i) := fun i =>
    ⟨(cm_trace_form_self_adjoint_and_galois_average_proof
        (CM i).conj (CM i).hconj_invol (CM i).tr (CM i).β (CM i).act (CM i).hact_comm).2,
     (centralizer_dim_le_two_g_proof (CM i).g (CM i).B_alg (CM i).hB_le (CM i).hB_dim).2⟩
  exact ⟨h_cm, proposition_2_1_model_proof (goelRMConstruct h_cm) retainedPlace
    (hret h_cm) (S h_cm) (hfrob h_cm)⟩

end GrhAlgebraicWeil
