-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrhAlgebraicWeil.Defs.Basic
public import GrhAlgebraicWeil.Defs.Inputs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

@[expose] public section

namespace GrhAlgebraicWeil

open scoped Topology ENNReal BigOperators
open Filter MeasureTheory

/-! ## Section 2.1: Monomial projection, Haar descent, support generation, Theorem 2.2 -/

private lemma cocycle_pow_mem_HK {H Γ : Type*} [Group H] [Group Γ]
    (S : GroupSurjection H Γ) (L : CosetLifts S) (h : H) (t : CosetSpace S.Γ_K) (k : ℕ) :
    (L.lift ((S.label h ^ k) • t))⁻¹ * h ^ k * L.lift t ∈ S.H_K := by
  have h1 : (L.lift (S.label (h ^ k) • t))⁻¹ * h ^ k * L.lift t ∈ S.H_K :=
    cocycle_mem_HK S L (h ^ k) t
  simpa [map_pow] using h1

private lemma cycleProduct_eq_lam {H Γ : Type*} [Group H] [Group Γ] {ι : Type*}
    (S : GroupSurjection H Γ) (L : CosetLifts S) (lam : ι → UnitaryChar S.H_K)
    (h : H) (t : CosetSpace S.Γ_K) (i : ι) (k : ℕ) :
    cycleProduct (monomialProj S L lam h) i t k =
      (lam i).toFun ⟨(L.lift ((S.label h ^ k) • t))⁻¹ * h ^ k * L.lift t,
        cocycle_pow_mem_HK S L h t k⟩ := by
  induction k with
  | zero =>
    unfold cycleProduct
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, one_smul, mul_one, inv_mul_cancel]
    exact ((lam i).toFun.map_one).symm
  | succ k ih =>
    unfold cycleProduct at ih ⊢
    rw [Finset.prod_range_succ, ih]
    dsimp [monomialProj]
    rw [mul_comm, ← map_mul]
    congr 1
    apply Subtype.ext
    change (L.lift (S.label h • (S.label h ^ k • t)))⁻¹ * h * L.lift (S.label h ^ k • t) *
        ((L.lift (S.label h ^ k • t))⁻¹ * h ^ k * L.lift t) =
      (L.lift (S.label h ^ (k + 1) • t))⁻¹ * h ^ (k + 1) * L.lift t
    have hsmul : S.label h • (S.label h ^ k • t) = S.label h ^ (k + 1) • t := by
      rw [smul_smul, ← pow_succ']
    rw [hsmul, pow_succ']
    group

theorem monomial_proj_hom_and_cycle_product_proof
    {H Γ : Type*} [Group H] [Group Γ] {ι : Type*}
    (S : GroupSurjection H Γ) (L : CosetLifts S) (lam : ι → UnitaryChar S.H_K) :
    monomialProj S L lam 1 = 1 ∧
    (∀ h₁ h₂ : H, monomialProj S L lam (h₁ * h₂) =
      monomialProj S L lam h₁ * monomialProj S L lam h₂) ∧
    (∀ (h : H) (t : CosetSpace S.Γ_K) (f : ℕ) (i : ι),
      (S.label h) ^ f • t = t →
      ∀ (hmem : returnElem h f (L.lift t) ∈ S.H_K),
        cycleProduct (monomialProj S L lam h) i t f =
          (lam i).toFun ⟨returnElem h f (L.lift t), hmem⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · ext : 1
    · exact map_one S.label
    · funext i t
      change (lam i).toFun ⟨(L.lift (S.label 1 • t))⁻¹ * 1 * L.lift t, cocycle_mem_HK S L 1 t⟩ = 1
      have h1 : (⟨(L.lift (S.label 1 • t))⁻¹ * 1 * L.lift t, cocycle_mem_HK S L 1 t⟩ : S.H_K) = 1 := by
        apply Subtype.ext
        simp [map_one]
      rw [h1, map_one]
  · intro h₁ h₂
    ext : 1
    · exact map_mul S.label h₁ h₂
    · funext i t
      change (lam i).toFun ⟨(L.lift (S.label (h₁ * h₂) • t))⁻¹ * (h₁ * h₂) * L.lift t,
          cocycle_mem_HK S L (h₁ * h₂) t⟩ =
        (lam i).toFun ⟨(L.lift (S.label h₁ • (S.label h₂ • t)))⁻¹ * h₁ * L.lift (S.label h₂ • t),
          cocycle_mem_HK S L h₁ (S.label h₂ • t)⟩ *
        (lam i).toFun ⟨(L.lift (S.label h₂ • t))⁻¹ * h₂ * L.lift t,
          cocycle_mem_HK S L h₂ t⟩
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      change (L.lift (S.label (h₁ * h₂) • t))⁻¹ * (h₁ * h₂) * L.lift t =
        (L.lift (S.label h₁ • (S.label h₂ • t)))⁻¹ * h₁ * L.lift (S.label h₂ • t) *
        ((L.lift (S.label h₂ • t))⁻¹ * h₂ * L.lift t)
      rw [map_mul, mul_smul]
      group
  · intro h t f i hcyc hmem
    rw [cycleProduct_eq_lam S L lam h t i f]
    congr 1
    apply Subtype.ext
    change (L.lift ((S.label h ^ f) • t))⁻¹ * h ^ f * L.lift t = returnElem h f (L.lift t)
    rw [hcyc]
    rfl

private def monomialProjHom {H Γ : Type*} [Group H] [Group Γ] {ι : Type*}
    (S : GroupSurjection H Γ) (L : CosetLifts S) (lam : ι → UnitaryChar S.H_K) :
    H →* MonomialElem Γ S.Γ_K ι where
  toFun := monomialProj S L lam
  map_one' := (monomial_proj_hom_and_cycle_product_proof S L lam).1
  map_mul' := (monomial_proj_hom_and_cycle_product_proof S L lam).2.1

private lemma monomialProj_pow {H Γ : Type*} [Group H] [Group Γ] {ι : Type*}
    (S : GroupSurjection H Γ) (L : CosetLifts S) (lam : ι → UnitaryChar S.H_K)
    (h : H) (j : ℕ) :
    monomialProj S L lam (h ^ j) = (monomialProj S L lam h) ^ j :=
  map_pow (monomialProjHom S L lam) h j

theorem haar_pushforward_lintegral_proof
    {H G : Type*} [Group H] [Group G] [MeasurableSpace H] [MeasurableSpace G]
    (μ_H : Measure H) [IsProbabilityMeasure μ_H]
    (hright : ∀ h : H, μ_H.map (· * h) = μ_H)
    (π : H →* G) (hπ : Measurable π)
    (hmul_meas : ∀ g : G, Measurable (fun x : G => x * g))
    (hmul_H_meas : ∀ h : H, Measurable (fun x : H => x * h))
    (F : G → ℝ≥0∞) (hF : Measurable F) :
    IsProbabilityMeasure (μ_H.map π) ∧
    (∀ h : H, (μ_H.map π).map (· * π h) = μ_H.map π) ∧
    ∫⁻ x, F x ∂(μ_H.map π) = ∫⁻ h, F (π h) ∂μ_H := by
  refine ⟨⟨by rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    ?_, MeasureTheory.lintegral_map hF hπ⟩
  intro h
  rw [Measure.map_map (hmul_meas (π h)) hπ]
  have hcomp : ((· * π h) ∘ (π : H → G)) = (π : H → G) ∘ (· * h) := by
    funext x
    exact (map_mul π x h).symm
  rw [hcomp, ← Measure.map_map hπ (hmul_H_meas h), hright h]

theorem support_generated_image_eq_range_proof
    {H G : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    [Group G] [TopologicalSpace G] [T2Space G]
    (π : H →* G) (hπ : Continuous π) (S : Set H)
    (hgen : closure (Subgroup.closure S : Set H) = Set.univ) :
    closure (Subgroup.closure (π '' S) : Set G) = Set.range π := by
  have hmap : (Subgroup.closure (π '' S) : Set G) = π '' (Subgroup.closure S : Set H) := by
    rw [← MonoidHom.map_closure]
    rfl
  rw [hmap]
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (Set.range π) := by
      rw [← Set.image_univ]
      exact (isCompact_univ.image hπ).isClosed
    refine closure_minimal ?_ hclosed
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · calc Set.range π = π '' Set.univ := (Set.image_univ).symm
      _ = π '' closure (Subgroup.closure S : Set H) := by rw [hgen]
      _ ⊆ closure (π '' (Subgroup.closure S : Set H)) := image_closure_subset_closure_image hπ

theorem band_subdivision_exp_bound_proof (T d : ℝ) (N : ℕ) (hd : 0 < d) (hN : 0 < N) :
    let δ : ℝ := d / (N : ℝ)
    let b : ℝ := Real.exp (-T / 2)
    let S : Fin N → ℝ := fun k => T + (k : ℝ) * δ
    DisjointBands S δ ∧
    (∀ t : ℝ, t ∈ Set.Ico T (T + d) ↔ ∃ k : Fin N, t ∈ Set.Ico (S k) (S k + δ)) ∧
    (∀ k : Fin N, Real.exp (S k) * b ^ 2 ≤ Real.exp d) := by
  intro δ b S
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < δ := div_pos hd hN_pos
  have hNδ : (N : ℝ) * δ = d := mul_div_cancel₀ d (ne_of_gt hN_pos)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have h1 : S i + δ ≤ S j := by
        dsimp [S]
        nlinarith
      linarith [hti.2, htj.1]
    · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have h1 : S j + δ ≤ S i := by
        dsimp [S]
        nlinarith
      linarith [htj.2, hti.1]
  · intro t
    constructor
    · intro ht
      have h0 : 0 ≤ (t - T) / δ := div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hδ_pos)
      have hlt : (t - T) / δ < (N : ℝ) := by
        rw [div_lt_iff₀ hδ_pos, hNδ]
        linarith [ht.2]
      have hm_lt : Nat.floor ((t - T) / δ) < N := (Nat.floor_lt h0).mpr hlt
      refine ⟨⟨Nat.floor ((t - T) / δ), hm_lt⟩, ?_, ?_⟩
      · dsimp [S]
        have hfl : (Nat.floor ((t - T) / δ) : ℝ) ≤ (t - T) / δ := Nat.floor_le h0
        have := (le_div_iff₀ hδ_pos).mp hfl
        linarith
      · dsimp [S]
        have hfl : (t - T) / δ < (Nat.floor ((t - T) / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hδ_pos).mp hfl
        linarith
    · rintro ⟨k, htk⟩
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.val
      have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      constructor
      · dsimp [S] at htk
        nlinarith [htk.1]
      · dsimp [S] at htk
        have : S k + δ ≤ T + d := by
          dsimp [S]
          nlinarith [hNδ]
        linarith [htk.2]
  · intro k
    have hb2 : b ^ 2 = Real.exp (-T) := by
      dsimp [b]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hb2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [S]
    have hk : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_of_lt k.isLt
    nlinarith [hNδ]

private lemma admittedShape_pullback {H G : Type*} {AffH : Set (H → ℝ)} {AffG : Set (G → ℝ)}
    (proj : H → G) (hpull : ∀ l ∈ AffG, (fun h => l (proj h)) ∈ AffH)
    {f : G → ℝ} (hf : AdmittedShape AffG f) :
    AdmittedShape AffH (fun h => f (proj h)) := by
  cases hf with
  | zero => exact AdmittedShape.zero
  | one => exact AdmittedShape.one
  | clipAffine hl r => exact AdmittedShape.clipAffine (hpull _ hl) r

private lemma admittedShape_measurable {G : Type*} [MeasurableSpace G] {AffG : Set (G → ℝ)}
    (hmeas : ∀ l ∈ AffG, Measurable l) {f : G → ℝ} (hf : AdmittedShape AffG f) :
    Measurable f := by
  cases hf with
  | zero => exact measurable_const
  | one => exact measurable_const
  | clipAffine hl r =>
    unfold clip
    exact measurable_const.min (measurable_const.max ((hmeas _ hl).sub measurable_const))

private lemma sumBandProfile_measurable {G : Type*} [MeasurableSpace G] {AffG : Set (G → ℝ)}
    (hmeas : ∀ l ∈ AffG, Measurable l) {m : ℕ} (T : Fin m → ℝ) (d : ℝ)
    (f : Fin m → G → ℝ) (hf : ∀ k, AdmittedShape AffG (f k)) (t : ℝ) :
    Measurable (sumBandProfile T d f t) := by
  unfold sumBandProfile bandProfile
  refine Finset.measurable_sum Finset.univ fun k _ => ?_
  by_cases ht : t ∈ Set.Ico (T k) (T k + d)
  · have hfun : (fun x : G => Real.exp (-T k / 2) *
        (Set.Ico (T k) (T k + d)).indicator (fun _ => f k x) t) =
        (fun x : G => Real.exp (-T k / 2) * f k x) := by
      funext x
      rw [Set.indicator_of_mem ht]
    rw [hfun]
    exact measurable_const.mul (admittedShape_measurable hmeas (hf k))
  · have hfun : (fun x : G => Real.exp (-T k / 2) *
        (Set.Ico (T k) (T k + d)).indicator (fun _ => f k x) t) = fun _ => 0 := by
      funext x
      rw [Set.indicator_of_notMem ht, mul_zero]
    rw [hfun]
    exact measurable_const

private lemma profileMass_descend
    {H G : Type*} [MeasurableSpace H] [MeasurableSpace G]
    (μ_H : Measure H) (π : H → G) (hπ : Measurable π)
    (P : ℝ → G → ℝ) (hP : ∀ t, Measurable (P t)) :
    profileMass (μ_H.map π) P = profileMass μ_H (fun t h => P t (π h)) := by
  unfold profileMass
  congr 1
  funext t
  exact MeasureTheory.lintegral_map (ENNReal.measurable_ofReal.comp (hP t)) hπ

private lemma profileMoment_descend
    {H G : Type*} [MeasurableSpace H] [MeasurableSpace G]
    (μ_H : Measure H) (π : H → G) (hπ : Measurable π)
    (P : ℝ → G → ℝ) (hP : ∀ t, Measurable (P t)) :
    profileMoment (μ_H.map π) P = profileMoment μ_H (fun t h => P t (π h)) := by
  unfold profileMoment
  congr 1
  funext t
  congr 1
  exact MeasureTheory.lintegral_map (ENNReal.measurable_ofReal.comp (hP t)) hπ

private lemma profileCorr_descend
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [DecidableEq Γ] [TopologicalSpace Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*} [Fintype ι]
    (M : GoelRMProp21Input H Γ Prime Place Ω ν ι)
    [Fintype (CosetSpace M.surj.Γ_K)] [DecidableEq (CosetSpace M.surj.Γ_K)]
    [TopologicalSpace (MonomialElem Γ M.surj.Γ_K ι)] [T2Space (MonomialElem Γ M.surj.Γ_K ι)]
    [MeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    [OpensMeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    (L : CosetLifts M.surj)
    (AffH : Set (H → ℝ))
    (BI : GoelRMBandsInput M L AffH)
    (P : ℝ → MonomialElem Γ M.surj.Γ_K ι → ℝ)
    (hP : ∀ t, Measurable (P t)) :
    let π : H → MonomialElem Γ M.surj.Γ_K ι :=
      monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar)
    profileCorr (BI.μ_H.map π) ν M.retainedPrime M.primeNorm (fun p ω => π (M.h_p p ω)) P =
      profileCorr BI.μ_H ν M.retainedPrime M.primeNorm M.h_p (fun t h => P t (π h)) := by
  intro π
  have hhom := monomial_proj_hom_and_cycle_product_proof M.surj L (fun i => (M.lam i).toUnitaryChar)
  unfold profileCorr
  congr 1
  funext p
  congr 1
  congr 1
  funext j
  congr 1
  funext t
  congr 1
  dsimp only [π]
  trans ∫⁻ h : H, ENNReal.ofReal (P t (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar) h)) *
    ∫⁻ ω : Ω, ENNReal.ofReal
      (P (t + ((j : ℕ) : ℝ) * Real.log (M.primeNorm p.1 : ℝ))
        (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar) h *
          (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar) (M.h_p p.1 ω)) ^ (j : ℕ))) ∂ν ∂BI.μ_H
  · exact MeasureTheory.lintegral_map (BI.measurable_eval_shift P hP p.1 (j : ℕ) t) BI.measurable_proj
  · congr 1
    funext h
    congr 1
    congr 1
    funext ω
    have hmul : monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar) h *
        (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar) (M.h_p p.1 ω)) ^ (j : ℕ) =
        monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar) (h * (M.h_p p.1 ω) ^ (j : ℕ)) := by
      rw [hhom.2.1, monomialProj_pow]
    rw [hmul]

private lemma profileCorr1_le_profileCorr
    {G Prime Ω : Type*} [Monoid G] [MeasurableSpace G] [MeasurableSpace Ω]
    (μ : Measure G) (ν : Measure Ω)
    (retained : Prime → Prop) (primeNorm : Prime → ℕ)
    (g_p : Prime → Ω → G) (P : ℝ → G → ℝ) :
    profileCorr1 μ ν retained primeNorm g_p P ≤
      profileCorr μ ν retained primeNorm g_p P := by
  unfold profileCorr1 profileCorr
  refine ENNReal.tsum_le_tsum fun p => ?_
  gcongr
  have h1 := ENNReal.le_tsum (f := fun j : ℕ+ =>
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
      (∫⁻ x : G, ENNReal.ofReal (P t x) *
        (∫⁻ ω : Ω,
          ENNReal.ofReal (P (t + ((j : ℕ) : ℝ) * Real.log (primeNorm p.1 : ℝ))
            (x * (g_p p.1 ω) ^ (j : ℕ))) ∂ν) ∂μ)) (1 : ℕ+)
  simpa using h1

private lemma affH_finset_sum {H α : Type*} {AffH : Set (H → ℝ)}
    (hconst : ∀ c : ℝ, (fun _ : H => c) ∈ AffH)
    (hadd : ∀ f g : H → ℝ, f ∈ AffH → g ∈ AffH → (fun h => f h + g h) ∈ AffH)
    (s : Finset α) (f : α → H → ℝ) (hf : ∀ a ∈ s, f a ∈ AffH) :
    (fun h : H => ∑ a ∈ s, f a h) ∈ AffH := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hconst 0
  | @insert a s ha ih =>
    have h1 : f a ∈ AffH := hf a (Finset.mem_insert_self a s)
    have h2 : (fun h : H => ∑ b ∈ s, f b h) ∈ AffH :=
      ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have heq : (fun h : H => ∑ b ∈ insert a s, f b h) =
        fun h : H => f a h + ∑ b ∈ s, f b h := by
      funext h
      exact Finset.sum_insert ha
    rw [heq]
    exact hadd _ _ h1 h2

private lemma affMonomial_measurable_and_pullback
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [DecidableEq Γ] [TopologicalSpace Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*} [Fintype ι]
    (M : GoelRMProp21Input H Γ Prime Place Ω ν ι)
    [Fintype (CosetSpace M.surj.Γ_K)] [DecidableEq (CosetSpace M.surj.Γ_K)]
    [TopologicalSpace (MonomialElem Γ M.surj.Γ_K ι)] [T2Space (MonomialElem Γ M.surj.Γ_K ι)]
    [MeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    [OpensMeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    (L : CosetLifts M.surj)
    (AffH : Set (H → ℝ))
    (BI : GoelRMBandsInput M L AffH)
    {l : MonomialElem Γ M.surj.Γ_K ι → ℝ}
    (hl : l ∈ AffMonomial Γ M.surj.Γ_K ι) :
    Measurable l ∧
      (fun h : H => l (monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h)) ∈ AffH := by
  rcases hl with ⟨c₀, a, b, c_reg, hl_eq⟩
  have hl_fn : l = fun g : MonomialElem Γ M.surj.Γ_K ι =>
      c₀ +
        ∑ i : ι, ∑ r : CosetSpace M.surj.Γ_K, ∑ t : CosetSpace M.surj.Γ_K,
          (if g.label • t = r then a i r t * (g.phase i t).re + b i r t * (g.phase i t).im else 0) +
        ∑ γ : Γ, if g.label = γ then c_reg γ else 0 := funext hl_eq
  constructor
  · rw [hl_fn]
    refine (measurable_const.add ?_).add ?_
    · refine Finset.measurable_sum Finset.univ fun i _ =>
        Finset.measurable_sum Finset.univ fun r _ =>
          Finset.measurable_sum Finset.univ fun t _ => ?_
      have hset : MeasurableSet {g : MonomialElem Γ M.surj.Γ_K ι | g.label • t = r} := by
        have hEq : {g : MonomialElem Γ M.surj.Γ_K ι | g.label • t = r} =
            ⋃ γ ∈ Finset.univ.filter (fun γ : Γ => γ • t = r),
              {g : MonomialElem Γ M.surj.Γ_K ι | g.label = γ} := by
          ext g
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · intro h; exact ⟨g.label, h, rfl⟩
          · rintro ⟨γ, hγ, rfl⟩; exact hγ
        rw [hEq]
        exact MeasurableSet.biUnion (Finset.countable_toSet _) fun γ _ => BI.measurable_label_eq γ
      have hre : Measurable (fun g : MonomialElem Γ M.surj.Γ_K ι => (g.phase i t).re) :=
        Complex.continuous_re.measurable.comp (BI.measurable_phase i t)
      have him : Measurable (fun g : MonomialElem Γ M.surj.Γ_K ι => (g.phase i t).im) :=
        Complex.continuous_im.measurable.comp (BI.measurable_phase i t)
      exact Measurable.ite hset
        ((measurable_const.mul hre).add (measurable_const.mul him)) measurable_const
    · refine Finset.measurable_sum Finset.univ fun γ _ => ?_
      exact Measurable.ite (BI.measurable_label_eq γ) measurable_const measurable_const
  · rw [hl_fn]
    refine BI.affH_add _ _ (BI.affH_add _ _ (BI.affH_const c₀) ?_) ?_
    · refine affH_finset_sum BI.affH_const BI.affH_add Finset.univ _ fun i _ =>
        affH_finset_sum BI.affH_const BI.affH_add Finset.univ _ fun r _ =>
          affH_finset_sum BI.affH_const BI.affH_add Finset.univ _ fun t _ => ?_
      have hterm :
          (fun h : H => if (monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).label • t = r
            then a i r t * ((monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).phase i t).re +
                 b i r t * ((monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).phase i t).im
            else 0) =
          (fun h : H =>
            a i r t * (if M.surj.label h • t = r then
              ((monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).phase i t).re else 0) +
            b i r t * (if M.surj.label h • t = r then
              ((monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).phase i t).im else 0)) := by
        funext h
        change (if M.surj.label h • t = r then _ else 0) = _
        split_ifs <;> ring
      rw [hterm]
      exact BI.affH_add _ _
        (BI.affH_smul _ _ (BI.ambient_coord_re i r t))
        (BI.affH_smul _ _ (BI.ambient_coord_im i r t))
    · refine affH_finset_sum BI.affH_const BI.affH_add Finset.univ _ fun γ _ => ?_
      have hterm :
          (fun h : H => if (monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).label = γ
            then c_reg γ else 0) =
          (fun h : H => c_reg γ * (if M.surj.label h = γ then (1 : ℝ) else 0)) := by
        funext h
        change (if M.surj.label h = γ then c_reg γ else 0) = _
        split_ifs <;> ring
      rw [hterm]
      exact BI.affH_smul _ _ (BI.ambient_coord_reg γ)

private lemma bands_ineq_monomial
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [DecidableEq Γ] [TopologicalSpace Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*} [Fintype ι]
    (M : GoelRMProp21Input H Γ Prime Place Ω ν ι)
    [Fintype (CosetSpace M.surj.Γ_K)] [DecidableEq (CosetSpace M.surj.Γ_K)]
    [TopologicalSpace (MonomialElem Γ M.surj.Γ_K ι)] [T2Space (MonomialElem Γ M.surj.Γ_K ι)]
    [MeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    [OpensMeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    (L : CosetLifts M.surj)
    (AffH : Set (H → ℝ))
    (BI : GoelRMBandsInput M L AffH)
    (d : ℝ) (hd_pos : 0 < d) :
    let π : H → MonomialElem Γ M.surj.Γ_K ι :=
      monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar)
    let μ_G : Measure (MonomialElem Γ M.surj.Γ_K ι) := BI.μ_H.map π
    let g_p : Prime → Ω → MonomialElem Γ M.surj.Γ_K ι := fun p ω => π (M.h_p p ω)
    ∃ c : ℝ → (MonomialElem Γ M.surj.Γ_K ι → ℝ) → ℝ≥0∞,
      (∃ M₀ : ℝ≥0∞, M₀ ≠ ⊤ ∧ ∀ T : ℝ, 0 ≤ T →
        c T (fun _ => 0) ≤ M₀ ∧ c T (fun _ => 1) ≤ M₀) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ l ∈ AffMonomial Γ M.surj.Γ_K ι,
        Measurable (fun r : ℝ => c T (fun x => clip (l x - r)))) ∧
      (∀ l ∈ AffMonomial Γ M.surj.Γ_K ι, ∀ B : ℝ, 0 < B →
        ∃ M_int : ℝ≥0∞, M_int ≠ ⊤ ∧ ∀ T : ℝ, 0 ≤ T →
          ∫⁻ r in Set.Icc (-B) B, c T (fun x => clip (l x - r)) ≤ M_int) ∧
      (∀ (m : ℕ) (T : Fin m → ℝ) (f : Fin m → MonomialElem Γ M.surj.Γ_K ι → ℝ),
        (∀ k, 0 ≤ T k) →
        (∀ k, AdmittedShape (AffMonomial Γ M.surj.Γ_K ι) (f k)) →
        DisjointBands T d →
        profileCorr μ_G ν M.retainedPrime M.primeNorm g_p (sumBandProfile T d f) ≤
          profileMass μ_G (sumBandProfile T d f) *
          profileMoment μ_G (sumBandProfile T d f) +
          ∑ k : Fin m, c (T k) (f k)) := by
  intro π μ_G g_p
  let N : ℕ := Nat.floor (d / BI.deltaMax) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := d / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos hd_pos hN_real_pos
  have hδ_le : δ ≤ BI.deltaMax := by
    dsimp [δ, N]
    rw [div_le_iff₀ hN_real_pos]
    have hfl : d / BI.deltaMax < (Nat.floor (d / BI.deltaMax) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfl' : d / BI.deltaMax < ((Nat.floor (d / BI.deltaMax) + 1 : ℕ) : ℝ) := by
      push_cast
      exact hfl
    have := (div_lt_iff₀ BI.deltaMax_pos).mp hfl'
    linarith
  let c : ℝ → (MonomialElem Γ M.surj.Γ_K ι → ℝ) → ℝ≥0∞ := fun T f =>
    ∑ j : Fin N, BI.costShort (T + (j : ℝ) * δ) δ (Real.exp (-T / 2)) (fun h => f (π h))
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · obtain ⟨K₀, hK₀_ne, hK₀⟩ := BI.cost_const_bound δ hδ_pos hδ_le
    refine ⟨(N : ℝ≥0∞) * (K₀ * ENNReal.ofReal (Real.exp d)), ?_, ?_⟩
    · apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
      exact ENNReal.mul_ne_top hK₀_ne ENNReal.ofReal_ne_top
    · intro T _
      have hsub := band_subdivision_exp_bound_proof T d N hd_pos hN_pos
      constructor
      · dsimp [c]
        calc ∑ j : Fin N, BI.costShort (T + (j : ℝ) * δ) δ (Real.exp (-T / 2)) (fun _ => 0)
            ≤ ∑ j : Fin N, K₀ * ENNReal.ofReal (Real.exp d) := by
              apply Finset.sum_le_sum
              intro j _
              calc BI.costShort (T + (j : ℝ) * δ) δ (Real.exp (-T / 2)) (fun _ => 0)
                  ≤ K₀ * ENNReal.ofReal (Real.exp (T + (j : ℝ) * δ) * (Real.exp (-T / 2)) ^ 2) :=
                    (hK₀ _ _ (Real.exp_pos _)).1
                _ ≤ K₀ * ENNReal.ofReal (Real.exp d) := by
                    gcongr
                    exact hsub.2.2 j
          _ = (N : ℝ≥0∞) * (K₀ * ENNReal.ofReal (Real.exp d)) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · dsimp [c]
        calc ∑ j : Fin N, BI.costShort (T + (j : ℝ) * δ) δ (Real.exp (-T / 2)) (fun _ => 1)
            ≤ ∑ j : Fin N, K₀ * ENNReal.ofReal (Real.exp d) := by
              apply Finset.sum_le_sum
              intro j _
              calc BI.costShort (T + (j : ℝ) * δ) δ (Real.exp (-T / 2)) (fun _ => 1)
                  ≤ K₀ * ENNReal.ofReal (Real.exp (T + (j : ℝ) * δ) * (Real.exp (-T / 2)) ^ 2) :=
                    (hK₀ _ _ (Real.exp_pos _)).2
                _ ≤ K₀ * ENNReal.ofReal (Real.exp d) := by
                    gcongr
                    exact hsub.2.2 j
          _ = (N : ℝ≥0∞) * (K₀ * ENNReal.ofReal (Real.exp d)) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro T _ l hl
    dsimp [c]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      BI.cost_measurable (T + (j : ℝ) * δ) δ (Real.exp (-T / 2)) (fun h => l (π h))
        hδ_pos hδ_le (Real.exp_pos _) (affMonomial_measurable_and_pullback M L AffH BI hl).2
  · intro l hl B hB
    obtain ⟨K, hK_ne, hK⟩ :=
      BI.cost_affine_bound (fun h => l (π h)) (affMonomial_measurable_and_pullback M L AffH BI hl).2
        B hB δ hδ_pos hδ_le
    refine ⟨(N : ℝ≥0∞) * (K * ENNReal.ofReal (Real.exp d)), ?_, ?_⟩
    · apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
      exact ENNReal.mul_ne_top hK_ne ENNReal.ofReal_ne_top
    · intro T _
      have hsub := band_subdivision_exp_bound_proof T d N hd_pos hN_pos
      dsimp [c]
      rw [lintegral_finsetSum]
      · calc ∑ j : Fin N, ∫⁻ r in Set.Icc (-B) B,
                BI.costShort (T + (j : ℝ) * δ) δ (Real.exp (-T / 2))
                  (fun h => clip (l (π h) - r))
            ≤ ∑ j : Fin N, K * ENNReal.ofReal (Real.exp d) := by
              apply Finset.sum_le_sum
              intro j _
              calc ∫⁻ r in Set.Icc (-B) B,
                      BI.costShort (T + (j : ℝ) * δ) δ (Real.exp (-T / 2))
                        (fun h => clip (l (π h) - r))
                  ≤ K * ENNReal.ofReal (Real.exp (T + (j : ℝ) * δ) * (Real.exp (-T / 2)) ^ 2) :=
                    hK _ _ (Real.exp_pos _)
                _ ≤ K * ENNReal.ofReal (Real.exp d) := by
                    gcongr
                    exact hsub.2.2 j
          _ = (N : ℝ≥0∞) * (K * ENNReal.ofReal (Real.exp d)) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · intro j _
        exact BI.cost_measurable (T + (j : ℝ) * δ) δ (Real.exp (-T / 2)) (fun h => l (π h))
          hδ_pos hδ_le (Real.exp_pos _) (affMonomial_measurable_and_pullback M L AffH BI hl).2
  · intro m T f _ hf hdisj
    by_cases htop : ∃ k : Fin m, c (T k) (f k) = ⊤
    · rcases htop with ⟨k₀, hk₀⟩
      have hsum_top : ∑ k : Fin m, c (T k) (f k) = ⊤ :=
        ENNReal.sum_eq_top.mpr ⟨k₀, Finset.mem_univ k₀, hk₀⟩
      rw [hsum_top, add_top]
      exact le_top
    · push Not at htop
      let e : Fin m × Fin N ≃ Fin (m * N) := finProdFinEquiv
      let S' : Fin (m * N) → ℝ := fun p => T (e.symm p).1 + ((e.symm p).2 : ℝ) * δ
      let b' : Fin (m * N) → ℝ := fun p => Real.exp (-T (e.symm p).1 / 2)
      let f_H' : Fin (m * N) → H → ℝ := fun p h => f (e.symm p).1 (π h)
      have hb'_pos : ∀ p, 0 < b' p := fun p => Real.exp_pos _
      have hf'_admitted : ∀ p, AdmittedShape AffH (f_H' p) := fun p =>
        admittedShape_pullback π (fun l hl => (affMonomial_measurable_and_pullback M L AffH BI hl).2)
          (hf (e.symm p).1)
      have hS'_disj : DisjointBands S' δ := by
        intro p₁ p₂ hp
        have hne : e.symm p₁ ≠ e.symm p₂ := fun h => hp (e.symm.injective h)
        by_cases hk : (e.symm p₁).1 = (e.symm p₂).1
        · have hj : (e.symm p₁).2 ≠ (e.symm p₂).2 := fun hj' =>
            hne (Prod.ext hk hj')
          have hsub := (band_subdivision_exp_bound_proof (T (e.symm p₁).1) d N hd_pos hN_pos).1
          dsimp [S']
          rw [← hk]
          exact hsub hj
        · have hsub1 := (band_subdivision_exp_bound_proof (T (e.symm p₁).1) d N hd_pos hN_pos).2.1
          have hsub2 := (band_subdivision_exp_bound_proof (T (e.symm p₂).1) d N hd_pos hN_pos).2.1
          rw [Set.disjoint_left]
          intro t ht1 ht2
          have ht1' : t ∈ Set.Ico (T (e.symm p₁).1) (T (e.symm p₁).1 + d) :=
            (hsub1 t).mpr ⟨(e.symm p₁).2, ht1⟩
          have ht2' : t ∈ Set.Ico (T (e.symm p₂).1) (T (e.symm p₂).1 + d) :=
            (hsub2 t).mpr ⟨(e.symm p₂).2, ht2⟩
          exact Set.disjoint_left.mp (hdisj hk) ht1' ht2'
      have hcost_fin : ∀ p : Fin (m * N), BI.costShort (S' p) δ (b' p) (f_H' p) ≠ ⊤ := by
        intro p hEq
        apply htop (e.symm p).1
        exact ENNReal.sum_eq_top.mpr ⟨(e.symm p).2, Finset.mem_univ _, hEq⟩
      have hP_meas : ∀ t : ℝ, Measurable (sumBandProfile T d f t) :=
        sumBandProfile_measurable
          (fun l hl => (affMonomial_measurable_and_pullback M L AffH BI hl).1) T d f hf
      have hprof_eq :
          (fun t h => sumBandProfile T d f t (π h)) =
          (fun t h => ∑ p : Fin (m * N),
            b' p * (Set.Ico (S' p) (S' p + δ)).indicator (fun _ => f_H' p h) t) := by
        funext t h
        rw [← Equiv.sum_comp e]
        rw [Fintype.sum_prod_type]
        dsimp [sumBandProfile, bandProfile]
        apply Finset.sum_congr rfl
        intro k _
        simp only [S', b', f_H', Equiv.symm_apply_apply]
        have hsub := band_subdivision_exp_bound_proof (T k) d N hd_pos hN_pos
        by_cases ht : t ∈ Set.Ico (T k) (T k + d)
        · rw [Set.indicator_of_mem ht]
          obtain ⟨j₀, hj₀⟩ := (hsub.2.1 t).mp ht
          rw [Finset.sum_eq_single j₀]
          · rw [Set.indicator_of_mem hj₀]
          · intro j _ hne
            have hnot : t ∉ Set.Ico (T k + (j : ℝ) * δ) (T k + (j : ℝ) * δ + δ) :=
              fun hmem => Set.disjoint_left.mp (hsub.1 hne) hmem hj₀
            rw [Set.indicator_of_notMem hnot, mul_zero]
          · intro habs; exact absurd (Finset.mem_univ j₀) habs
        · rw [Set.indicator_of_notMem ht, mul_zero]
          symm
          apply Finset.sum_eq_zero
          intro j _
          have hnot : t ∉ Set.Ico (T k + (j : ℝ) * δ) (T k + (j : ℝ) * δ + δ) :=
            fun hmem => ht ((hsub.2.1 t).mpr ⟨j, hmem⟩)
          rw [Set.indicator_of_notMem hnot, mul_zero]
      rw [profileCorr_descend M L AffH BI _ hP_meas,
          profileMass_descend BI.μ_H π BI.measurable_proj _ hP_meas,
          profileMoment_descend BI.μ_H π BI.measurable_proj _ hP_meas,
          hprof_eq]
      calc profileCorr BI.μ_H ν M.retainedPrime M.primeNorm M.h_p
            (fun t h => ∑ p : Fin (m * N),
              b' p * (Set.Ico (S' p) (S' p + δ)).indicator (fun _ => f_H' p h) t)
          ≤ profileMass BI.μ_H
              (fun t h => ∑ p : Fin (m * N),
                b' p * (Set.Ico (S' p) (S' p + δ)).indicator (fun _ => f_H' p h) t) *
            profileMoment BI.μ_H
              (fun t h => ∑ p : Fin (m * N),
                b' p * (Set.Ico (S' p) (S' p + δ)).indicator (fun _ => f_H' p h) t) +
            ∑ p : Fin (m * N), BI.costShort (S' p) δ (b' p) (f_H' p) :=
              BI.correlation_short_bound (m * N) S' δ b' f_H' hδ_pos hδ_le
                hb'_pos hf'_admitted hS'_disj hcost_fin
        _ = profileMass BI.μ_H
              (fun t h => ∑ p : Fin (m * N),
                b' p * (Set.Ico (S' p) (S' p + δ)).indicator (fun _ => f_H' p h) t) *
            profileMoment BI.μ_H
              (fun t h => ∑ p : Fin (m * N),
                b' p * (Set.Ico (S' p) (S' p + δ)).indicator (fun _ => f_H' p h) t) +
            ∑ k : Fin m, c (T k) (f k) := by
              congr 1
              rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
              apply Finset.sum_congr rfl
              intro k _
              dsimp [c, S', b', f_H']
              simp only [Equiv.symm_apply_apply]

private lemma cycle_product_ae
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [TopologicalSpace Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*}
    (M : GoelRMProp21Input H Γ Prime Place Ω ν ι)
    (L : CosetLifts M.surj)
    (p : Prime) (hp : M.retainedPrime p) :
    ∀ᵐ ω ∂ν, ∀ (t : CosetSpace M.surj.Γ_K) (i : ι),
      cycleProduct (monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) (M.h_p p ω))
        i t (M.cycleLen p ω t) = M.psi i (M.cyclePlace p ω t) := by
  filter_upwards [M.goodEvent_ae p hp] with ω hω t i
  have hcyc : (M.surj.label (M.h_p p ω)) ^ (M.cycleLen p ω t) • t = t :=
    (M.cycleLen_exact p ω t hp hω).2.1
  have hmem : returnElem (M.h_p p ω) (M.cycleLen p ω t) (L.lift t) ∈ M.surj.H_K := by
    have h1 := cocycle_pow_mem_HK M.surj L (M.h_p p ω) t (M.cycleLen p ω t)
    rwa [hcyc] at h1
  rw [(monomial_proj_hom_and_cycle_product_proof M.surj L (fun j => (M.lam j).toUnitaryChar)).2.2
    (M.h_p p ω) t (M.cycleLen p ω t) i hcyc hmem]
  have hxt : ((M.surj.label (L.lift t) : Γ) : CosetSpace M.surj.Γ_K) = t := L.label_mk t
  have hmatch := M.eigenvalue_match p ω (M.surj.label (L.lift t)) (L.lift t) i hp hω rfl
  simp only [hxt] at hmatch
  exact hmatch hmem

theorem theorem_2_2_bands_proof
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [DecidableEq Γ] [TopologicalSpace Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*} [Fintype ι]
    (M : GoelRMProp21Input H Γ Prime Place Ω ν ι)
    [Fintype (CosetSpace M.surj.Γ_K)] [DecidableEq (CosetSpace M.surj.Γ_K)]
    [TopologicalSpace (MonomialElem Γ M.surj.Γ_K ι)] [T2Space (MonomialElem Γ M.surj.Γ_K ι)]
    [MeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    [OpensMeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    (L : CosetLifts M.surj)
    (AffH : Set (H → ℝ))
    (BI : GoelRMBandsInput M L AffH)
    (d : ℝ) (hd_pos : 0 < d) (_hd_lt : d < Real.log 2) :
    let π : H → MonomialElem Γ M.surj.Γ_K ι :=
      monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar)
    let μ_G : Measure (MonomialElem Γ M.surj.Γ_K ι) := BI.μ_H.map π
    let g_p : Prime → Ω → MonomialElem Γ M.surj.Γ_K ι := fun p ω => π (M.h_p p ω)
    IsProbabilityMeasure μ_G ∧
    (∀ h : H, μ_G.map (· * π h) = μ_G) ∧
    closure (Subgroup.closure (lawSupportUnion ν M.retainedPrime g_p) :
      Set (MonomialElem Γ M.surj.Γ_K ι)) = Set.range π ∧
    profileMass μ_G (bandProfile 0 d (fun _ => 1)) = ENNReal.ofReal d ∧
    (∀ p : Prime, M.retainedPrime p →
      ∀ᵐ ω ∂ν, ∀ (t : CosetSpace M.surj.Γ_K) (i : ι),
        cycleProduct (g_p p ω) i t (M.cycleLen p ω t) = M.psi i (M.cyclePlace p ω t)) ∧
    ∃ c : ℝ → (MonomialElem Γ M.surj.Γ_K ι → ℝ) → ℝ≥0∞,
      (∃ M₀ : ℝ≥0∞, M₀ ≠ ⊤ ∧ ∀ T : ℝ, 0 ≤ T →
        c T (fun _ => 0) ≤ M₀ ∧ c T (fun _ => 1) ≤ M₀) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ l ∈ AffMonomial Γ M.surj.Γ_K ι,
        Measurable (fun r : ℝ => c T (fun x => clip (l x - r)))) ∧
      (∀ l ∈ AffMonomial Γ M.surj.Γ_K ι, ∀ B : ℝ, 0 < B →
        ∃ M_int : ℝ≥0∞, M_int ≠ ⊤ ∧ ∀ T : ℝ, 0 ≤ T →
          ∫⁻ r in Set.Icc (-B) B, c T (fun x => clip (l x - r)) ≤ M_int) ∧
      (∀ (m : ℕ) (T : Fin m → ℝ) (f : Fin m → MonomialElem Γ M.surj.Γ_K ι → ℝ),
        (∀ k, 0 ≤ T k) →
        (∀ k, AdmittedShape (AffMonomial Γ M.surj.Γ_K ι) (f k)) →
        DisjointBands T d →
        profileCorr μ_G ν M.retainedPrime M.primeNorm g_p (sumBandProfile T d f) ≤
          profileMass μ_G (sumBandProfile T d f) *
          profileMoment μ_G (sumBandProfile T d f) +
          ∑ k : Fin m, c (T k) (f k)) := by
  intro π μ_G g_p
  have : IsProbabilityMeasure BI.μ_H := BI.prob_μ_H
  let πHom : H →* MonomialElem Γ M.surj.Γ_K ι :=
    monomialProjHom M.surj L (fun i => (M.lam i).toUnitaryChar)
  have hpush := haar_pushforward_lintegral_proof BI.μ_H BI.haar_right_inv πHom
    BI.measurable_proj BI.measurable_mul_G BI.measurable_mul_H (fun _ => 0) measurable_const
  have hprob : IsProbabilityMeasure μ_G := hpush.1
  have hgen_img : closure (Subgroup.closure (π '' lawSupportUnion ν M.retainedPrime M.h_p) :
      Set (MonomialElem Γ M.surj.Γ_K ι)) = Set.range π :=
    support_generated_image_eq_range_proof πHom BI.continuous_proj
      (lawSupportUnion ν M.retainedPrime M.h_p) M.supp_generates
  have hsupp_sub : π '' lawSupportUnion ν M.retainedPrime M.h_p ⊆
      lawSupportUnion ν M.retainedPrime g_p := by
    rintro y ⟨x, hx, rfl⟩
    simp only [lawSupportUnion, Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨p, hp, hxp⟩
    refine ⟨p, hp, ?_⟩
    intro U hU hπx
    have hV_open : IsOpen (π ⁻¹' U) := BI.continuous_proj.isOpen_preimage U hU
    have hpos : 0 < (ν.map (M.h_p p)) (π ⁻¹' U) := hxp (π ⁻¹' U) hV_open hπx
    have hmap : ν.map (g_p p) = (ν.map (M.h_p p)).map π :=
      (Measure.map_map BI.measurable_proj (M.measurable_h_p p hp)).symm
    rw [hmap]
    exact lt_of_lt_of_le hpos (Measure.le_map_apply BI.measurable_proj.aemeasurable U)
  have hgen_gp : closure (Subgroup.closure (lawSupportUnion ν M.retainedPrime g_p) :
      Set (MonomialElem Γ M.surj.Γ_K ι)) = Set.range π := by
    apply Set.Subset.antisymm
    · have hclosed : IsClosed (Set.range π) := by
        rw [← Set.image_univ]
        exact (isCompact_univ.image BI.continuous_proj).isClosed
      have hsub_range : lawSupportUnion ν M.retainedPrime g_p ⊆ Set.range π := by
        intro y hy
        by_contra hy_not
        simp only [lawSupportUnion, Set.mem_iUnion, Set.mem_ofPred_eq] at hy
        rcases hy with ⟨p, hp, hyp⟩
        have hopen : IsOpen (Set.range π)ᶜ := hclosed.isOpen_compl
        have hpos : 0 < (ν.map (g_p p)) (Set.range π)ᶜ := hyp (Set.range π)ᶜ hopen hy_not
        have hmeas_gp : Measurable (g_p p) := BI.measurable_proj.comp (M.measurable_h_p p hp)
        have hpre : (g_p p) ⁻¹' (Set.range π)ᶜ = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, Set.mem_empty_iff_false,
            iff_false, not_not]
          exact ⟨M.h_p p ω, rfl⟩
        rw [Measure.map_apply hmeas_gp hopen.measurableSet, hpre, measure_empty] at hpos
        exact lt_irrefl 0 hpos
      have hsub_sg : (Subgroup.closure (lawSupportUnion ν M.retainedPrime g_p) :
          Set (MonomialElem Γ M.surj.Γ_K ι)) ⊆ Set.range π := by
        intro y hy
        refine Subgroup.closure_induction
          (p := fun z _ => z ∈ Set.range π)
          (fun z hz => hsub_range hz)
          ⟨1, map_one πHom⟩
          (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [← ha, ← hb]; exact map_mul πHom a b⟩)
          (fun _ _ ⟨a, ha⟩ => ⟨a⁻¹, by rw [← ha]; exact map_inv πHom a⟩)
          hy
      exact closure_minimal hsub_sg hclosed
    · rw [← hgen_img]
      exact closure_mono (Subgroup.closure_mono hsupp_sub)
  refine ⟨hprob, hpush.2.1, hgen_gp, ?_, fun p hp => cycle_product_ae M L p hp,
    bands_ineq_monomial M L AffH BI d hd_pos⟩
  unfold profileMass bandProfile
  have hinner : ∀ t : ℝ,
      (∫⁻ _ : MonomialElem Γ M.surj.Γ_K ι,
        ENNReal.ofReal (Real.exp (-0 / 2) * (Set.Ico (0 : ℝ) (0 + d)).indicator (fun _ => (1 : ℝ)) t) ∂μ_G) =
      (Set.Ico (0 : ℝ) d).indicator (1 : ℝ → ℝ≥0∞) t := by
    intro t
    rw [lintegral_const, measure_univ, mul_one]
    simp only [neg_zero, zero_div, Real.exp_zero, one_mul, zero_add]
    by_cases ht : t ∈ Set.Ico (0 : ℝ) d
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, ENNReal.ofReal_one, Pi.one_apply]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
  simp_rw [hinner]
  rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]

theorem theorem_2_2_von_liechtenstein_Cstar_proof
    {H Γ : Type*} [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [DecidableEq Γ] [TopologicalSpace Γ]
    {Prime Place Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {ι : Type*} [Fintype ι]
    (M : GoelRMProp21Input H Γ Prime Place Ω ν ι)
    [Fintype (CosetSpace M.surj.Γ_K)] [DecidableEq (CosetSpace M.surj.Γ_K)]
    [TopologicalSpace (MonomialElem Γ M.surj.Γ_K ι)] [T2Space (MonomialElem Γ M.surj.Γ_K ι)]
    [MeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    [OpensMeasurableSpace (MonomialElem Γ M.surj.Γ_K ι)]
    (L : CosetLifts M.surj)
    (AffH : Set (H → ℝ))
    (BI : GoelRMBandsInput M L AffH)
    (d : ℝ) (hd_pos : 0 < d) (hd_lt : d < Real.log 2) :
    let π : H → MonomialElem Γ M.surj.Γ_K ι :=
      monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar)
    let μ_G : Measure (MonomialElem Γ M.surj.Γ_K ι) := BI.μ_H.map π
    let g_p : Prime → Ω → MonomialElem Γ M.surj.Γ_K ι := fun p ω => π (M.h_p p ω)
    (∀ p : Prime, M.retainedPrime p →
      ∀ᵐ ω ∂ν, ∀ (t : CosetSpace M.surj.Γ_K) (i : ι),
        cycleProduct (g_p p ω) i t (M.cycleLen p ω t) = M.psi i (M.cyclePlace p ω t)) ∧
    ∃ c : ℝ → (MonomialElem Γ M.surj.Γ_K ι → ℝ) → ℝ≥0∞,
      (∃ M₀ : ℝ≥0∞, M₀ ≠ ⊤ ∧ ∀ T : ℝ, 0 ≤ T →
        c T (fun _ => 0) ≤ M₀ ∧ c T (fun _ => 1) ≤ M₀) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ l ∈ AffMonomial Γ M.surj.Γ_K ι,
        Measurable (fun r : ℝ => c T (fun x => clip (l x - r)))) ∧
      (∀ l ∈ AffMonomial Γ M.surj.Γ_K ι, ∀ B : ℝ, 0 < B →
        ∃ M_int : ℝ≥0∞, M_int ≠ ⊤ ∧ ∀ T : ℝ, 0 ≤ T →
          ∫⁻ r in Set.Icc (-B) B, c T (fun x => clip (l x - r)) ≤ M_int) ∧
      (∀ (y : ℝ) (f₀ f₁ : MonomialElem Γ M.surj.Γ_K ι → ℝ), d < y →
        AdmittedShape (AffMonomial Γ M.surj.Γ_K ι) f₀ →
        AdmittedShape (AffMonomial Γ M.surj.Γ_K ι) f₁ →
        let T : Fin 2 → ℝ := ![0, y]
        let f : Fin 2 → MonomialElem Γ M.surj.Γ_K ι → ℝ := ![f₀, f₁]
        profileCorr1 μ_G ν M.retainedPrime M.primeNorm g_p (sumBandProfile T d f) ≤
          profileMass μ_G (sumBandProfile T d f) *
          profileMoment μ_G (sumBandProfile T d f) +
          c 0 f₀ + c y f₁) ∧
      (∀ (m q : ℕ) (f : Fin m → MonomialElem Γ M.surj.Γ_K ι → ℝ), 2 ≤ q →
        (∀ k, AdmittedShape (AffMonomial Γ M.surj.Γ_K ι) (f k)) →
        let T : Fin m → ℝ := fun k => (k : ℝ) * Real.log (q : ℝ)
        profileCorr μ_G ν M.retainedPrime M.primeNorm g_p (sumBandProfile T d f) ≤
          profileMass μ_G (sumBandProfile T d f) *
          profileMoment μ_G (sumBandProfile T d f) +
          ∑ k : Fin m, c (T k) (f k)) := by
  intro π μ_G g_p
  obtain ⟨c, hM₀, hmeas, hint, hineq⟩ := bands_ineq_monomial M L AffH BI d hd_pos
  refine ⟨fun p hp => cycle_product_ae M L p hp, c, hM₀, hmeas, hint, ?_, ?_⟩
  · intro y f₀ f₁ hy hf₀ hf₁ T f
    have hT0 : ∀ k : Fin 2, 0 ≤ T k := by
      intro k; fin_cases k
      · simp [T]
      · simp [T]; linarith
    have hf : ∀ k : Fin 2, AdmittedShape (AffMonomial Γ M.surj.Γ_K ι) (f k) := by
      intro k; fin_cases k
      · exact hf₀
      · exact hf₁
    have hdisj : DisjointBands T d := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · rw [Set.disjoint_left]; intro t ht1 ht2; simp [T] at ht1 ht2; linarith [ht1.2, ht2.1]
      · rw [Set.disjoint_left]; intro t ht1 ht2; simp [T] at ht1 ht2; linarith [ht1.1, ht2.2]
      · exact absurd rfl hij
    calc profileCorr1 μ_G ν M.retainedPrime M.primeNorm g_p (sumBandProfile T d f)
        ≤ profileCorr μ_G ν M.retainedPrime M.primeNorm g_p (sumBandProfile T d f) :=
          profileCorr1_le_profileCorr μ_G ν M.retainedPrime M.primeNorm g_p (sumBandProfile T d f)
      _ ≤ profileMass μ_G (sumBandProfile T d f) *
          profileMoment μ_G (sumBandProfile T d f) +
          ∑ k : Fin 2, c (T k) (f k) := hineq 2 T f hT0 hf hdisj
      _ = profileMass μ_G (sumBandProfile T d f) *
          profileMoment μ_G (sumBandProfile T d f) + c 0 f₀ + c y f₁ := by
          simp [Fin.sum_univ_two, T, f, add_assoc]
  · intro m q f hq hf T
    have hlog2_le : Real.log 2 ≤ Real.log (q : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast hq
    have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (lt_trans hd_pos hd_lt) hlog2_le
    have hT0 : ∀ k : Fin m, 0 ≤ T k := fun k =>
      mul_nonneg (Nat.cast_nonneg k.val) (le_of_lt hlogq_pos)
    have hdisj : DisjointBands T d := by
      intro i j hij
      rw [Set.disjoint_left]
      intro t hti htj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hle : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hstep : T i + d ≤ T j := by
          dsimp [T]
          nlinarith [hd_lt, hlog2_le]
        linarith [hti.2, htj.1]
      · have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hstep : T j + d ≤ T i := by
          dsimp [T]
          nlinarith [hd_lt, hlog2_le]
        linarith [htj.2, hti.1]
    exact hineq m T f hT0 hf hdisj

end GrhAlgebraicWeil
