-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrhAlgebraicWeil.Defs.Basic
public import GrhAlgebraicWeil.Defs.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace GrhAlgebraicWeil

open scoped BigOperators Matrix

/-! ## Section 4 Concrete Geometry (§4.1 & §4.2, Unconditional Proofs) -/

theorem galois_orbit_averaging_semisimple_proof
    {k V G : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [Group G] (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : G →* (V ≃ₗ[k] V))
    (W : Submodule k V)
    (hW_inv : ∀ (g : G) (w : V), w ∈ W → ρ g w ∈ W)
    (p : V →ₗ[k] V)
    (hp_range : ∀ v : V, p v ∈ W)
    (hp_fix : ∀ w : V, w ∈ W → p w = w)
    (hp_N : ∀ n ∈ N, ∀ v : V, p (ρ n v) = ρ n (p v)) :
    ∃ p_avg : V →ₗ[k] V,
      (∀ v : V, p_avg v ∈ W) ∧
      (∀ w : V, w ∈ W → p_avg w = w) ∧
      (∀ (g : G) (v : V), p_avg (ρ g v) = ρ g (p_avg v)) := by
  have hconj_well : ∀ g₁ g₂ : G, (g₁ : G ⧸ N) = (g₂ : G ⧸ N) →
      (ρ g₁).toLinearMap ∘ₗ p ∘ₗ (ρ g₁⁻¹).toLinearMap =
      (ρ g₂).toLinearMap ∘ₗ p ∘ₗ (ρ g₂⁻¹).toLinearMap := by
    intro g₁ g₂ hq
    rw [QuotientGroup.eq] at hq
    -- `g₁⁻¹ * g₂ ∈ N`, so `g₂ = g₁ * n` with `n ∈ N`
    set n : G := g₁⁻¹ * g₂
    have hn : n ∈ N := hq
    have hg2 : g₂ = g₁ * n := by simp [n]
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hg2]
    have hinv : ρ (g₁ * n)⁻¹ v = ρ n⁻¹ (ρ g₁⁻¹ v) := by
      rw [mul_inv_rev, map_mul]
      rfl
    have hmul : ρ (g₁ * n) (p (ρ n⁻¹ (ρ g₁⁻¹ v))) =
        ρ g₁ (ρ n (p (ρ n⁻¹ (ρ g₁⁻¹ v)))) := by
      rw [map_mul]
      rfl
    rw [hinv, hmul, hp_N n⁻¹ (N.inv_mem hn)]
    have hcancel : ρ n (ρ n⁻¹ (p (ρ g₁⁻¹ v))) = p (ρ g₁⁻¹ v) := by
      have : ρ n (ρ n⁻¹ (p (ρ g₁⁻¹ v))) = (ρ n * ρ n⁻¹) (p (ρ g₁⁻¹ v)) := rfl
      rw [this, ← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hcancel]
  let conjCoset : G ⧸ N → V →ₗ[k] V :=
    Quotient.lift (fun g : G => (ρ g).toLinearMap ∘ₗ p ∘ₗ (ρ g⁻¹).toLinearMap)
      (fun g₁ g₂ hrel => hconj_well g₁ g₂ (Quotient.sound hrel))
  let p_avg : V →ₗ[k] V := ((Fintype.card (G ⧸ N) : k)⁻¹) • ∑ q : G ⧸ N, conjCoset q
  have hcard_ne : (Fintype.card (G ⧸ N) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨p_avg, ?_, ?_, ?_⟩
  · intro v
    change ((Fintype.card (G ⧸ N) : k)⁻¹ • ∑ q : G ⧸ N, conjCoset q) v ∈ W
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    apply W.smul_mem
    apply W.sum_mem
    intro q _
    refine QuotientGroup.induction_on q (fun g => ?_)
    change ρ g (p (ρ g⁻¹ v)) ∈ W
    exact hW_inv g _ (hp_range _)
  · intro w hw
    change ((Fintype.card (G ⧸ N) : k)⁻¹ • ∑ q : G ⧸ N, conjCoset q) w = w
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ q : G ⧸ N, conjCoset q w = w := by
      intro q
      refine QuotientGroup.induction_on q (fun g => ?_)
      change ρ g (p (ρ g⁻¹ w)) = w
      rw [hp_fix _ (hW_inv g⁻¹ w hw)]
      have hmul : ρ g (ρ g⁻¹ w) = (ρ g * ρ g⁻¹) w := rfl
      rw [hmul, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  · intro g v
    change ((Fintype.card (G ⧸ N) : k)⁻¹ • ∑ q : G ⧸ N, conjCoset q) (ρ g v) =
      ρ g (((Fintype.card (G ⧸ N) : k)⁻¹ • ∑ q : G ⧸ N, conjCoset q) v)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    congr 1
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft (g : G ⧸ N)) _ _ ?_
    intro q
    refine QuotientGroup.induction_on q (fun h => ?_)
    have hmul_q : (Equiv.mulLeft (g : G ⧸ N)) (h : G ⧸ N) = ((g * h : G) : G ⧸ N) := rfl
    rw [hmul_q]
    change ρ g (ρ h (p (ρ h⁻¹ v))) = ρ (g * h) (p (ρ (g * h)⁻¹ (ρ g v)))
    have h1 : ρ (g * h)⁻¹ (ρ g v) = ρ h⁻¹ v := by
      have hmul : ρ (g * h)⁻¹ (ρ g v) = (ρ (g * h)⁻¹ * ρ g) v := rfl
      rw [hmul, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have h2 : ρ g (ρ h (p (ρ h⁻¹ v))) = ρ (g * h) (p (ρ h⁻¹ v)) := by
      rw [map_mul]
      rfl
    rw [h1, h2]

/-- Helper: a `Basis ι k (ι → k)` consisting of simultaneous `H`-eigenvectors of `ρ`
yields a diagonalization `P * ρ h.1 * P.inv = Matrix.diagonal (fun j => χ j h)`. -/
private lemma isPotentiallyAbelian_of_eigenbasis
    {G k ι : Type*} [Group G] [Field k] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι k) (H : Subgroup G) (hFI : H.FiniteIndex)
    (B : Module.Basis ι k (ι → k)) (χ : ι → H →* k)
    (heig : ∀ (j : ι) (h : H), ρ h.1 *ᵥ B j = χ j h • B j) :
    IsPotentiallyAbelian ρ := by
  refine ⟨H, hFI, ?_⟩
  let Q : Matrix ι ι k := (Pi.basisFun k ι).toMatrix B
  let P_mat : Matrix ι ι k := B.toMatrix (Pi.basisFun k ι)
  let P : (Matrix ι ι k)ˣ :=
    { val := P_mat
      inv := Q
      val_inv := B.toMatrix_mul_toMatrix_flip (Pi.basisFun k ι)
      inv_val := (Pi.basisFun k ι).toMatrix_mul_toMatrix_flip B }
  refine ⟨P, χ, ?_⟩
  intro h
  have hQ_col : ∀ j r : ι, Q r j = B j r := fun j r => by
    dsimp [Q]
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hmul : ρ h.1 * Q = Q * Matrix.diagonal (fun j => χ j h) := by
    ext r j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have h1 : (ρ h.1 *ᵥ B j) r = (χ j h • B j) r := congrFun (heig j h) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    calc ∑ l : ι, ρ h.1 r l * Q l j
        = ∑ l : ι, ρ h.1 r l * B j l := by
            apply Finset.sum_congr rfl; intro l _; rw [hQ_col]
      _ = χ j h * B j r := h1
      _ = Q r j * χ j h := by rw [hQ_col, mul_comm]
  change P_mat * ρ h.1 * Q = Matrix.diagonal (fun j => χ j h)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, P.val_inv, Matrix.one_mul]

/-- Helper: in a simultaneously diagonalized representation on `H`, any `H`-invariant
subspace `W` containing a sum of eigenvectors from distinct characters contains every
summand individually. -/
private lemma eigenspace_sum_mem_of_invariant
    {G k ι : Type*} [Group G] [Field k] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι k) (H : Subgroup G)
    (W : Submodule k (ι → k)) (hW : ∀ (h : H) (v : ι → k), v ∈ W → ρ h.1 *ᵥ v ∈ W)
    (S : Finset (H →* k)) (f : (H →* k) → (ι → k))
    (hf : ∀ c ∈ S, ∀ h : H, ρ h.1 *ᵥ f c = c h • f c)
    (hsum : ∑ c ∈ S, f c ∈ W) :
    ∀ c ∈ S, f c ∈ W := by
  classical
  induction S using Finset.strongInduction generalizing f with
  | H S ih =>
    intro c hc
    by_cases hcard : S.card ≤ 1
    · have hS_eq : S = {c} := by
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨c, hc⟩
        rcases Finset.card_eq_one.mp (le_antisymm hcard h1) with ⟨a, ha⟩
        rw [ha] at hc ⊢
        simp only [Finset.mem_singleton] at hc
        rw [hc]
      rw [hS_eq, Finset.sum_singleton] at hsum
      exact hsum
    · push Not at hcard
      have hne_other : (S.erase c).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hc]
        omega
      rcases hne_other with ⟨c₀, hc₀_mem⟩
      have hc₀_ne : c₀ ≠ c := Finset.ne_of_mem_erase hc₀_mem
      have hc₀_S : c₀ ∈ S := Finset.mem_of_mem_erase hc₀_mem
      have hex_h : ∃ h : H, c h ≠ c₀ h := by
        by_contra hall
        push Not at hall
        exact hc₀_ne (DFunLike.ext c₀ c (fun h => (hall h).symm))
      rcases hex_h with ⟨h, hh⟩
      let w : ι → k := ρ h.1 *ᵥ (∑ d ∈ S, f d) - c₀ h • (∑ d ∈ S, f d)
      have hw_W : w ∈ W := W.sub_mem (hW h _ hsum) (W.smul_mem (c₀ h) hsum)
      let f' : (H →* k) → (ι → k) := fun d => (d h - c₀ h) • f d
      have hw_eq : w = ∑ d ∈ S.erase c₀, f' d := by
        have h1 : ρ h.1 *ᵥ (∑ d ∈ S, f d) = ∑ d ∈ S, d h • f d := by
          rw [Matrix.mulVec_sum]
          apply Finset.sum_congr rfl
          intro d hd
          exact hf d hd h
        have h2 : c₀ h • (∑ d ∈ S, f d) = ∑ d ∈ S, c₀ h • f d := Finset.smul_sum
        change ρ h.1 *ᵥ (∑ d ∈ S, f d) - c₀ h • (∑ d ∈ S, f d) = _
        rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase S _ hc₀_S]
        simp only [sub_self, zero_add]
        apply Finset.sum_congr rfl
        intro d _
        exact (sub_smul (d h) (c₀ h) (f d)).symm
      rw [hw_eq] at hw_W
      have hf' : ∀ d ∈ S.erase c₀, ∀ h' : H, ρ h'.1 *ᵥ f' d = d h' • f' d := by
        intro d hd h'
        dsimp [f']
        rw [Matrix.mulVec_smul, hf d (Finset.mem_of_mem_erase hd) h', smul_comm]
      have hc_er : c ∈ S.erase c₀ := Finset.mem_erase.mpr ⟨Ne.symm hc₀_ne, hc⟩
      have hscaled : f' c ∈ W :=
        ih (S.erase c₀) (Finset.erase_ssubset hc₀_S) f' hf' hw_W c hc_er
      have hne0 : c h - c₀ h ≠ 0 := sub_ne_zero.mpr hh
      have hfc : f c = (c h - c₀ h)⁻¹ • f' c := by
        dsimp [f']
        rw [smul_smul, inv_mul_cancel₀ hne0, one_smul]
      rw [hfc]
      exact W.smul_mem _ hscaled

theorem potentially_abelian_closure_proof
    {G k : Type*} [Group G] [Field k] :
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (ρ₁ : G →* Matrix ι₁ ι₁ k) (ρ₂ : G →* Matrix ι₂ ι₂ k),
      IsPotentiallyAbelian ρ₁ → IsPotentiallyAbelian ρ₂ →
      IsPotentiallyAbelian (tensorMatrixHom ρ₁ ρ₂)) ∧
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (ρ₁ : G →* Matrix ι₁ ι₁ k) (ρ₂ : G →* Matrix ι₂ ι₂ k),
      IsPotentiallyAbelian ρ₁ → IsPotentiallyAbelian ρ₂ →
      IsPotentiallyAbelian (directSumMatrixHom ρ₁ ρ₂)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι k),
      IsPotentiallyAbelian ρ → IsPotentiallyAbelian (dualMatrixHom ρ)) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι k),
      (Set.range ρ).Finite → IsPotentiallyAbelian ρ) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι k),
      HasCommutingLineIdempotents ρ → IsPotentiallyAbelian ρ) ∧
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (ρ : G →* Matrix ι₁ ι₁ k) (σ : G →* Matrix ι₂ ι₂ k),
      IsPotentiallyAbelian ρ → IsEquivariantSubquotient ρ σ →
      IsPotentiallyAbelian σ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Tensor (Kronecker) product
    intro ι₁ ι₂ _ _ _ _ ρ₁ ρ₂ ⟨H₁, hFI₁, P₁, χ₁, hdiag₁⟩ ⟨H₂, hFI₂, P₂, χ₂, hdiag₂⟩
    have : H₁.FiniteIndex := hFI₁
    have : H₂.FiniteIndex := hFI₂
    refine ⟨H₁ ⊓ H₂, inferInstance, ?_⟩
    let P : (Matrix (ι₁ × ι₂) (ι₁ × ι₂) k)ˣ :=
      { val := Matrix.kroneckerMap (· * ·) (P₁ : Matrix ι₁ ι₁ k) (P₂ : Matrix ι₂ ι₂ k)
        inv := Matrix.kroneckerMap (· * ·) P₁.inv P₂.inv
        val_inv := by rw [← Matrix.mul_kronecker_mul, P₁.val_inv, P₂.val_inv]; simp
        inv_val := by rw [← Matrix.mul_kronecker_mul, P₁.inv_val, P₂.inv_val]; simp }
    let χ : ι₁ × ι₂ → (H₁ ⊓ H₂ : Subgroup G) →* k := fun p =>
      { toFun := fun h => χ₁ p.1 ⟨h.1, h.2.1⟩ * χ₂ p.2 ⟨h.1, h.2.2⟩
        map_one' := by change χ₁ p.1 1 * χ₂ p.2 1 = 1; simp
        map_mul' := fun x y => by
          have hx1 : (⟨(x * y).1, (x * y).2.1⟩ : H₁) = ⟨x.1, x.2.1⟩ * ⟨y.1, y.2.1⟩ := rfl
          have hx2 : (⟨(x * y).1, (x * y).2.2⟩ : H₂) = ⟨x.1, x.2.2⟩ * ⟨y.1, y.2.2⟩ := rfl
          rw [hx1, hx2, map_mul, map_mul]; ring }
    refine ⟨P, χ, ?_⟩
    intro h
    change Matrix.kroneckerMap (· * ·) (P₁ : Matrix _ _ k) (P₂ : Matrix _ _ k) *
        Matrix.kroneckerMap (· * ·) (ρ₁ h.1) (ρ₂ h.1) *
        Matrix.kroneckerMap (· * ·) P₁.inv P₂.inv =
      Matrix.diagonal (fun p => χ₁ p.1 ⟨h.1, h.2.1⟩ * χ₂ p.2 ⟨h.1, h.2.2⟩)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hdiag₁ ⟨h.1, h.2.1⟩, hdiag₂ ⟨h.1, h.2.2⟩, Matrix.diagonal_kronecker_diagonal]
  · -- 2. Direct sum
    intro ι₁ ι₂ _ _ _ _ ρ₁ ρ₂ ⟨H₁, hFI₁, P₁, χ₁, hdiag₁⟩ ⟨H₂, hFI₂, P₂, χ₂, hdiag₂⟩
    have : H₁.FiniteIndex := hFI₁
    have : H₂.FiniteIndex := hFI₂
    refine ⟨H₁ ⊓ H₂, inferInstance, ?_⟩
    let P : (Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) k)ˣ :=
      { val := Matrix.fromBlocks (P₁ : Matrix ι₁ ι₁ k) 0 0 (P₂ : Matrix ι₂ ι₂ k)
        inv := Matrix.fromBlocks P₁.inv 0 0 P₂.inv
        val_inv := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
        inv_val := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one] }
    let χ : ι₁ ⊕ ι₂ → (H₁ ⊓ H₂ : Subgroup G) →* k := fun s =>
      match s with
      | Sum.inl i =>
        { toFun := fun h => χ₁ i ⟨h.1, h.2.1⟩
          map_one' := by change χ₁ i 1 = 1; simp
          map_mul' := fun x y => by
            have hx1 : (⟨(x * y).1, (x * y).2.1⟩ : H₁) = ⟨x.1, x.2.1⟩ * ⟨y.1, y.2.1⟩ := rfl
            rw [hx1, map_mul] }
      | Sum.inr j =>
        { toFun := fun h => χ₂ j ⟨h.1, h.2.2⟩
          map_one' := by change χ₂ j 1 = 1; simp
          map_mul' := fun x y => by
            have hx2 : (⟨(x * y).1, (x * y).2.2⟩ : H₂) = ⟨x.1, x.2.2⟩ * ⟨y.1, y.2.2⟩ := rfl
            rw [hx2, map_mul] }
    refine ⟨P, χ, ?_⟩
    intro h
    change Matrix.fromBlocks (P₁ : Matrix _ _ k) 0 0 (P₂ : Matrix _ _ k) *
        Matrix.fromBlocks (ρ₁ h.1) 0 0 (ρ₂ h.1) *
        Matrix.fromBlocks P₁.inv 0 0 P₂.inv = Matrix.diagonal (fun s => χ s h)
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [hdiag₁ ⟨h.1, h.2.1⟩, hdiag₂ ⟨h.1, h.2.2⟩]
    ext a b
    rcases a with a | a <;> rcases b with b | b <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, χ]
  · -- 3. Dual
    intro ι _ _ ρ ⟨H, hFI, P, χ, hdiag⟩
    refine ⟨H, hFI, ?_⟩
    let Q : (Matrix ι ι k)ˣ :=
      { val := P.invᵀ
        inv := (P : Matrix ι ι k)ᵀ
        val_inv := by rw [← Matrix.transpose_mul, P.val_inv, Matrix.transpose_one]
        inv_val := by rw [← Matrix.transpose_mul, P.inv_val, Matrix.transpose_one] }
    let χ_dual : ι → H →* k := fun i =>
      { toFun := fun h => χ i h⁻¹
        map_one' := by simp
        map_mul' := fun x y => by rw [mul_inv_rev, map_mul, mul_comm] }
    refine ⟨Q, χ_dual, ?_⟩
    intro h
    change P.invᵀ * (ρ h.1⁻¹)ᵀ * (P : Matrix ι ι k)ᵀ = Matrix.diagonal (fun i => χ i h⁻¹)
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
    have hh : (P : Matrix ι ι k) * (ρ h.1⁻¹ * P.inv) = Matrix.diagonal (fun i => χ i h⁻¹) := by
      rw [← mul_assoc]; exact hdiag h⁻¹
    rw [hh, Matrix.diagonal_transpose]
  · -- 4. Finite image
    intro ι _ _ ρ hfin
    have hFI : ρ.ker.FiniteIndex := by
      have : Finite (Set.range ρ) := Set.finite_coe_iff.mpr hfin
      let f : G ⧸ ρ.ker → Set.range ρ :=
        Quotient.lift (fun g : G => ⟨ρ g, g, rfl⟩) (fun g₁ g₂ hrel => by
          apply Subtype.ext
          have hmem : g₁⁻¹ * g₂ ∈ ρ.ker := QuotientGroup.eq.mp (Quotient.sound hrel)
          have h1 : ρ (g₁⁻¹ * g₂) = 1 := hmem
          have h2 : ρ g₁ * ρ (g₁⁻¹ * g₂) = ρ g₁ := by rw [h1, mul_one]
          rw [← map_mul, mul_inv_cancel_left] at h2
          exact h2.symm)
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hq
        refine QuotientGroup.induction_on q₁ (fun g₁ => ?_) q₂ hq
        intro q₂ hq
        refine QuotientGroup.induction_on q₂ (fun g₂ => ?_) hq
        intro hq
        have hval : ρ g₁ = ρ g₂ := congrArg Subtype.val hq
        apply QuotientGroup.eq.mpr
        change ρ (g₁⁻¹ * g₂) = 1
        rw [map_mul, ← hval, ← map_mul, inv_mul_cancel, map_one]
      have : Finite (G ⧸ ρ.ker) := Finite.of_injective f hf_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    refine ⟨ρ.ker, hFI, 1, fun _ => 1, ?_⟩
    intro h
    have hk : ρ h.1 = 1 := h.2
    simp [hk, Matrix.diagonal_one]
  · -- 5. Commuting orthogonal nonzero line idempotents
    intro ι _ _ ρ ⟨H, hFI, e, hidem, horth, hsum, hnz, hcomm⟩
    have hex_v : ∀ j : ι, ∃ u : ι → k, e j u ≠ 0 := by
      intro j
      by_contra hall
      push Not at hall
      exact hnz j (LinearMap.ext hall)
    let v : ι → (ι → k) := fun j => e j (Classical.choose (hex_v j))
    have hv_ne : ∀ j : ι, v j ≠ 0 := fun j => Classical.choose_spec (hex_v j)
    have hv_fix : ∀ j : ι, e j (v j) = v j := fun j => by
      dsimp [v]
      exact LinearMap.congr_fun (hidem j) (Classical.choose (hex_v j))
    have hv_orth : ∀ i j : ι, i ≠ j → e i (v j) = 0 := fun i j hij => by
      dsimp [v]
      exact LinearMap.congr_fun (horth i j hij) (Classical.choose (hex_v j))
    have hv_li : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 := congrArg (e j) hc
      rw [map_zero, map_sum] at h0
      have hterm : ∀ i : ι, e j (c i • v i) = if i = j then c j • v j else 0 := by
        intro i
        rw [map_smul]
        by_cases hij : i = j
        · subst hij; simp [hv_fix]
        · simp [hij, hv_orth j i (Ne.symm hij)]
      simp_rw [hterm] at h0
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
      exact (smul_eq_zero.mp h0).resolve_right (hv_ne j)
    by_cases hne : Nonempty ι
    · have hcard : Fintype.card ι = Module.finrank k (ι → k) := (Module.finrank_pi k).symm
      let B : Module.Basis ι k (ι → k) := basisOfLinearIndependentOfCardEqFinrank hv_li hcard
      have hB_eq : ∀ j : ι, B j = v j := fun j => by simp [B]
      have heig_raw : ∀ (j : ι) (h : H), ρ h.1 *ᵥ v j = B.repr (ρ h.1 *ᵥ v j) j • v j := by
        intro j h
        have hmem : e j (ρ h.1 *ᵥ v j) = ρ h.1 *ᵥ v j := by
          rw [hcomm h j (v j), hv_fix j]
        have hexp := B.sum_repr (ρ h.1 *ᵥ v j)
        have happ := congrArg (e j) hexp
        rw [hmem, map_sum] at happ
        have hterm : ∀ i : ι, e j (B.repr (ρ h.1 *ᵥ v j) i • B i) =
            if i = j then B.repr (ρ h.1 *ᵥ v j) j • v j else 0 := by
          intro i
          rw [map_smul, hB_eq]
          by_cases hij : i = j
          · subst hij; simp [hv_fix]
          · simp [hij, hv_orth j i (Ne.symm hij)]
        simp_rw [hterm] at happ
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at happ
        exact happ.symm
      let χ : ι → H →* k := fun j =>
        { toFun := fun h => B.repr (ρ h.1 *ᵥ v j) j
          map_one' := by
            have h1 := heig_raw j 1
            have h1' : ρ (1 : H).1 *ᵥ v j = v j := by simp
            have hsub : (B.repr (ρ (1 : H).1 *ᵥ v j) j - 1) • v j = 0 := by
              rw [sub_smul, one_smul, ← h1, h1', sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hv_ne j))
          map_mul' := fun x y => by
            have hxy := heig_raw j (x * y)
            have hy := heig_raw j y
            have hx := heig_raw j x
            have hlhs : ρ (x * y).1 *ᵥ v j =
                (B.repr (ρ x.1 *ᵥ v j) j * B.repr (ρ y.1 *ᵥ v j) j) • v j := by
              calc ρ (x * y).1 *ᵥ v j
                  = ρ x.1 *ᵥ (ρ y.1 *ᵥ v j) := by
                      change ρ (x.1 * y.1) *ᵥ v j = _
                      rw [map_mul, Matrix.mulVec_mulVec]
                _ = ρ x.1 *ᵥ (B.repr (ρ y.1 *ᵥ v j) j • v j) := by rw [← hy]
                _ = B.repr (ρ y.1 *ᵥ v j) j • (ρ x.1 *ᵥ v j) := Matrix.mulVec_smul _ _ _
                _ = B.repr (ρ y.1 *ᵥ v j) j • (B.repr (ρ x.1 *ᵥ v j) j • v j) := by rw [← hx]
                _ = (B.repr (ρ x.1 *ᵥ v j) j * B.repr (ρ y.1 *ᵥ v j) j) • v j := by
                      rw [smul_smul, mul_comm]
            have hsub : (B.repr (ρ (x * y).1 *ᵥ v j) j -
                B.repr (ρ x.1 *ᵥ v j) j * B.repr (ρ y.1 *ᵥ v j) j) • v j = 0 := by
              rw [sub_smul, ← hxy, ← hlhs, sub_self]
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hv_ne j)) }
      exact isPotentiallyAbelian_of_eigenbasis ρ H hFI B χ (fun j h => by
        rw [hB_eq]; exact heig_raw j h)
    · have hempty : IsEmpty ι := not_nonempty_iff.mp hne
      refine ⟨H, hFI, 1, fun i => hempty.elim i, fun _ => ?_⟩
      ext i; exact hempty.elim i
  · -- 6. Equivariant subquotients
    classical
    intro ι₁ ι₂ _ _ _ _ ρ σ ⟨H, hFI, P, χ, hdiag⟩ ⟨W₁, W₂, hW₂le, hW₁, hW₂, e, he⟩
    let S_eig : Set (ι₂ → k) := {w : ι₂ → k | ∃ c : H →* k, ∀ h : H, σ h.1 *ᵥ w = c h • w}
    have hP_eig : ∀ (i : ι₁) (h : H),
        ρ h.1 *ᵥ (P.inv *ᵥ Pi.single i (1 : k)) = χ i h • (P.inv *ᵥ Pi.single i (1 : k)) := by
      intro i h
      have h1 : ρ h.1 * P.inv = P.inv * Matrix.diagonal (fun j => χ j h) := by
        calc ρ h.1 * P.inv
            = P.inv * (P : Matrix ι₁ ι₁ k) * ρ h.1 * P.inv := by rw [P.inv_val, Matrix.one_mul]
          _ = P.inv * ((P : Matrix ι₁ ι₁ k) * ρ h.1 * P.inv) := by simp [Matrix.mul_assoc]
          _ = P.inv * Matrix.diagonal (fun j => χ j h) := by rw [hdiag h]
      rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]
      have hsing : Matrix.diagonal (fun j => χ j h) *ᵥ Pi.single (M := fun _ => k) i 1 =
          χ i h • Pi.single (M := fun _ => k) i 1 := by
        funext j
        rw [Matrix.mulVec_diagonal]
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      rw [hsing, Matrix.mulVec_smul]
    have hspan : Submodule.span k S_eig = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨⟨v, hv₁⟩, hq⟩ := Submodule.Quotient.mk_surjective (W₂.comap W₁.subtype) (e.symm y)
      have hy_eq : y = e (Submodule.Quotient.mk ⟨v, hv₁⟩) := by
        rw [hq, LinearEquiv.apply_symm_apply]
      let C : Finset (H →* k) := Finset.univ.image χ
      let f : (H →* k) → (ι₁ → k) := fun c =>
        ∑ i ∈ Finset.univ.filter (fun i : ι₁ => χ i = c),
          ((P : Matrix ι₁ ι₁ k) *ᵥ v) i • (P.inv *ᵥ Pi.single i (1 : k))
      have hv_decomp : v = ∑ c ∈ C, f c := by
        have hv1 : v = ∑ i : ι₁, ((P : Matrix ι₁ ι₁ k) *ᵥ v) i • (P.inv *ᵥ Pi.single i (1 : k)) := by
          have hPv : (P : Matrix ι₁ ι₁ k) *ᵥ v =
              ∑ i : ι₁, ((P : Matrix ι₁ ι₁ k) *ᵥ v) i • Pi.single i (1 : k) := by
            funext j; simp [Finset.sum_apply, Pi.single_apply]
          calc v = (P.inv * (P : Matrix ι₁ ι₁ k)) *ᵥ v := by rw [P.inv_val, Matrix.one_mulVec]
            _ = P.inv *ᵥ ((P : Matrix ι₁ ι₁ k) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = P.inv *ᵥ (∑ i : ι₁, ((P : Matrix ι₁ ι₁ k) *ᵥ v) i • Pi.single i (1 : k)) := by rw [← hPv]
            _ = ∑ i : ι₁, ((P : Matrix ι₁ ι₁ k) *ᵥ v) i • (P.inv *ᵥ Pi.single i (1 : k)) := by
                rw [Matrix.mulVec_sum]
                apply Finset.sum_congr rfl
                intro i _; rw [Matrix.mulVec_smul]
        rw [hv1]
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem χ (Finset.mem_univ i)) _
      have hf_eig : ∀ c ∈ C, ∀ h : H, ρ h.1 *ᵥ f c = c h • f c := by
        intro c _ h
        dsimp [f]
        rw [Matrix.mulVec_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hci : χ i = c := (Finset.mem_filter.mp hi).2
        rw [Matrix.mulVec_smul]
        change ((P : Matrix ι₁ ι₁ k) *ᵥ v) i • (ρ h.1 *ᵥ (P.inv *ᵥ Pi.single i (1 : k))) = _
        rw [hP_eig i h, hci, smul_comm]
        rfl
      have hf_mem : ∀ c ∈ C, f c ∈ W₁ :=
        eigenspace_sum_mem_of_invariant ρ H W₁ (fun h u hu => hW₁ h.1 u hu) C f hf_eig (hv_decomp ▸ hv₁)
      have hv_sub : (⟨v, hv₁⟩ : W₁) = ∑ c ∈ C.attach, (⟨f c.1, hf_mem c.1 c.2⟩ : W₁) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        simpa using hv_decomp.trans (Finset.sum_attach C f).symm
      rw [hy_eq, hv_sub]
      change e ((W₂.comap W₁.subtype).mkQ (∑ c ∈ C.attach, (⟨f c.1, hf_mem c.1 c.2⟩ : W₁))) ∈
        Submodule.span k S_eig
      rw [map_sum, map_sum]
      apply Submodule.sum_mem
      intro c _
      apply Submodule.subset_span
      refine ⟨c.1, ?_⟩
      intro h
      change σ h.1 *ᵥ e (Submodule.Quotient.mk ⟨f c.1, hf_mem c.1 c.2⟩) =
        c.1 h • e (Submodule.Quotient.mk ⟨f c.1, hf_mem c.1 c.2⟩)
      rw [he h.1 ⟨f c.1, hf_mem c.1 c.2⟩]
      have hvec : (⟨ρ h.1 *ᵥ f c.1, hW₁ h.1 (f c.1) (hf_mem c.1 c.2)⟩ : W₁) =
          c.1 h • (⟨f c.1, hf_mem c.1 c.2⟩ : W₁) := by
        apply Subtype.ext
        exact hf_eig c.1 c.2 h
      rw [hvec, Submodule.Quotient.mk_smul, map_smul]
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent k S_eig
    rw [hspan] at ht_span
    let B_t : Module.Basis t k (ι₂ → k) := Module.Basis.mk ht_li
      (by rw [Subtype.range_coe_subtype]; exact le_of_eq ht_span.symm)
    have : Finite t := Module.Finite.finite_basis B_t
    let _ : Fintype t := Fintype.ofFinite t
    have hcard : Fintype.card ι₂ = Fintype.card t := by
      rw [← Module.finrank_pi (R := k), Module.finrank_eq_card_basis B_t]
    let φ : ι₂ ≃ t := Fintype.equivOfCardEq hcard
    let B : Module.Basis ι₂ k (ι₂ → k) := B_t.reindex φ.symm
    have hB_mem : ∀ j : ι₂, B j ∈ S_eig := fun j => by
      have h1 : B j = (φ j : ι₂ → k) := by
        simp [B, B_t]
      rw [h1]
      exact ht_sub (φ j).2
    let χ' : ι₂ → H →* k := fun j => Classical.choose (hB_mem j)
    have heig' : ∀ (j : ι₂) (h : H), σ h.1 *ᵥ B j = χ' j h • B j :=
      fun j => Classical.choose_spec (hB_mem j)
    exact isPotentiallyAbelian_of_eigenbasis σ H hFI B χ' heig'

theorem diagonal_hypersurface_euler_char_proof (m : ℕ) (hm : 1 ≤ m) :
    (∀ k : ℕ, (m : ℤ) ∣ (1 - (m : ℤ)) ^ k - 1) ∧
    diagBlockEulerQ m 0 = 0 ∧
    diagBlockEulerQ m 1 = 0 ∧
    (∀ k : ℕ, 2 ≤ k → (diagEulerGenCoeff m k : ℚ) = diagBlockEulerQ m k) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (1 - (m : ℤ)) ^ (k + 1) - 1 =
          (1 - (m : ℤ)) * ((1 - (m : ℤ)) ^ k - 1) - (m : ℤ) := by ring
      rw [hstep]
      exact dvd_sub (dvd_mul_of_dvd_right ih _) dvd_rfl
  · simp [diagBlockEulerQ]
  · simp [diagBlockEulerQ, hmQ]
  · intro k hk
    have hZ : (m : ℤ) * diagEulerGenCoeff m k =
        (m : ℤ) * (k : ℤ) + ((1 - (m : ℤ)) ^ k - 1) := by
      have hbin : (1 + (-(m : ℤ))) ^ k =
          ∑ j ∈ Finset.range (k + 1), (1 : ℤ) ^ j * (-(m : ℤ)) ^ (k - j) * (Nat.choose k j : ℤ) :=
        add_pow (1 : ℤ) (-(m : ℤ)) k
      have h1 : (1 - (m : ℤ)) ^ k =
          ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ) * (-(m : ℤ)) ^ (k - j) := by
        simpa [sub_eq_add_neg, mul_comm] using hbin
      have hk1 : k + 1 = (k - 1) + 1 + 1 := by omega
      rw [hk1, Finset.sum_range_succ, Finset.sum_range_succ] at h1
      have htop1 : k - ((k - 1) + 1) = 0 := by omega
      have htop2 : k - (k - 1) = 1 := by omega
      have hch1 : Nat.choose k ((k - 1) + 1) = 1 := by
        have : (k - 1) + 1 = k := by omega
        rw [this, Nat.choose_self]
      have hch2 : Nat.choose k (k - 1) = k := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ k)]
        have : k - (k - 1) = 1 := by omega
        rw [this, Nat.choose_one_right]
      rw [htop1, htop2, hch1, hch2] at h1
      simp only [pow_zero, pow_one, Nat.cast_one, mul_one] at h1
      have hsum : ∑ j ∈ Finset.range (k - 1), (Nat.choose k j : ℤ) * (-(m : ℤ)) ^ (k - j) =
          (m : ℤ) * diagEulerGenCoeff m k := by
        unfold diagEulerGenCoeff
        rw [← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjlt : j < k - 1 := Finset.mem_range.mp hj
        have hexp : k - j = (k - 2 - j) + 2 := by omega
        rw [hexp, pow_add]
        ring
      rw [hsum] at h1
      linarith
    have hQ : (m : ℚ) * (diagEulerGenCoeff m k : ℚ) =
        (m : ℚ) * (k : ℚ) + (((1 - (m : ℤ)) ^ k - 1 : ℤ) : ℚ) := by
      exact_mod_cast hZ
    unfold diagBlockEulerQ
    field_simp [hmQ]
    linarith

private lemma zmod_root_pow_add {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1) (a b : ZMod m) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have hdiv : (a.val + b.val) = m * ((a.val + b.val) / m) + (a.val + b.val) % m :=
    (Nat.div_add_mod _ _).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma zmod_root_pow_sum {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : ζ ^ m = 1)
    {ι : Type*} (s : Finset ι) (f : ι → ZMod m) :
    ζ ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, ζ ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmod_root_pow_add hζ, ih]

private lemma zmod_sum_prim_root {m : ℕ} [NeZero m] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (x : ZMod m) :
    ∑ b : ZMod m, ζ ^ (x * b).val = if x = 0 then (m : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hmul : ζ ^ x.val * ∑ b : ZMod m, ζ ^ (x * b).val = ∑ b : ZMod m, ζ ^ (x * b).val := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ ?_
      intro b
      change ζ ^ x.val * ζ ^ (x * b).val = ζ ^ (x * (b + 1)).val
      rw [← zmod_root_pow_add hζ.pow_eq_one]
      have : x + x * b = x * (b + 1) := by ring
      rw [this]
    have hne1 : ζ ^ x.val ≠ 1 := by
      intro heq
      have hdvd : m ∣ x.val := hζ.dvd_of_pow_eq_one x.val heq
      have hlt : x.val < m := ZMod.val_lt x
      have hpos : 0 < x.val := by
        by_contra h0
        have hv : x.val = 0 := by omega
        exact hx ((ZMod.val_eq_zero x).mp hv)
      exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    have hsub : (ζ ^ x.val - 1) * ∑ b : ZMod m, ζ ^ (x * b).val = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

theorem diagonal_hypersurface_primitive_trace_count_proof
    {r m : ℕ} [NeZero m] (hr : 3 ≤ r) (hm : 2 ≤ m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (d : Fin r → ZMod m) :
    ((-1 : ℂ) ^ (r - 2)) *
      (∑ lam : ZMod m, (diagBlockEulerQ m (blockCount d lam) : ℂ) - ((r : ℂ) - 1)) =
      diagLefschetzPrimitiveTrace d ∧
    diagLefschetzPrimitiveTrace d = diagPrimitiveCharSum ζ d := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_parity : (-1 : ℂ) ^ (r - 2) = (-1 : ℂ) ^ r := by
    have hr2 : r = (r - 2) + 2 := by omega
    conv_rhs => rw [hr2, pow_add]
    ring
  refine ⟨?_, ?_⟩
  · have hsum_counts : ∑ lam : ZMod m, (blockCount d lam : ℂ) = (r : ℂ) := by
      have hnat : ∑ lam : ZMod m, blockCount d lam = r := by
        unfold blockCount
        have := Finset.card_eq_sum_card_fiberwise
          (f := d) (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (ZMod m)))
          (fun _ _ => Finset.mem_univ _)
        simpa [Finset.card_univ, Fintype.card_fin] using this.symm
      exact_mod_cast hnat
    have hterm : ∀ lam : ZMod m,
        (diagBlockEulerQ m (blockCount d lam) : ℂ) =
          (blockCount d lam : ℂ) + ((1 - (m : ℂ)) ^ (blockCount d lam) - 1) / (m : ℂ) := by
      intro lam
      unfold diagBlockEulerQ
      push_cast
      rfl
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, hsum_counts, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    unfold diagLefschetzPrimitiveTrace
    field_simp [hmC]
    ring
  · unfold diagLefschetzPrimitiveTrace diagPrimitiveCharSum
    have hnonzero_sum : ∀ x : ZMod m,
        ∑ b ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), ζ ^ (x * b).val =
          if x = 0 then (m : ℂ) - 1 else -1 := by
      intro x
      have hsplit : ∑ b : ZMod m, ζ ^ (x * b).val =
          ζ ^ (x * (0 : ZMod m)).val +
            ∑ b ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), ζ ^ (x * b).val := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod m))]
        congr 1
        apply Finset.sum_congr
        · ext b; simp [Finset.mem_erase, Finset.mem_filter]
        · intros; rfl
      have htot := zmod_sum_prim_root hζ x
      simp only [mul_zero, ZMod.val_zero, pow_zero] at hsplit
      by_cases hx : x = 0
      · subst hx
        simp only [↓reduceIte] at htot ⊢
        linear_combination htot - hsplit
      · simp only [hx, ↓reduceIte] at htot ⊢
        linear_combination htot - hsplit
    have hprod_eq : ∀ lam : ZMod m,
        ((-1 : ℂ) ^ (r - 2)) * (1 - (m : ℂ)) ^ (blockCount d lam) =
          ∏ i : Fin r, ∑ b ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0),
            ζ ^ ((d i - lam) * b).val := by
      intro lam
      have hfactor : ∀ i : Fin r,
          ∑ b ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0), ζ ^ ((d i - lam) * b).val =
            if d i = lam then (m : ℂ) - 1 else -1 := by
        intro i
        rw [hnonzero_sum (d i - lam)]
        simp only [sub_eq_zero]
      simp_rw [hfactor]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard_not : (Finset.univ.filter (fun i : Fin r => ¬ d i = lam)).card =
          r - blockCount d lam := by
        unfold blockCount
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin r))) (p := fun i : Fin r => d i = lam)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hcard_eq : (Finset.univ.filter (fun i : Fin r => d i = lam)).card = blockCount d lam := rfl
      rw [hcard_eq, hcard_not, hpow_parity]
      have hle : blockCount d lam ≤ r := by
        unfold blockCount
        calc (Finset.univ.filter (fun i : Fin r => d i = lam)).card
            ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = r := by simp
      have hneg : (m : ℂ) - 1 = (-1 : ℂ) * (1 - (m : ℂ)) := by ring
      rw [hneg, mul_pow]
      calc (-1 : ℂ) ^ r * (1 - (m : ℂ)) ^ blockCount d lam
          = (-1 : ℂ) ^ (blockCount d lam + (r - blockCount d lam)) *
              (1 - (m : ℂ)) ^ blockCount d lam := by rw [Nat.add_sub_of_le hle]
        _ = (-1 : ℂ) ^ blockCount d lam * (1 - (m : ℂ)) ^ blockCount d lam *
              (-1 : ℂ) ^ (r - blockCount d lam) := by rw [pow_add]; ring
    rw [div_mul_eq_mul_div, Finset.mul_sum]
    simp_rw [hprod_eq]
    have hexpand : ∀ lam : ZMod m,
        ∏ i : Fin r, ∑ b ∈ (Finset.univ : Finset (ZMod m)).filter (· ≠ 0),
            ζ ^ ((d i - lam) * b).val =
          ∑ b ∈ (Finset.univ : Finset (Fin r → ZMod m)).filter (fun b => ∀ i, b i ≠ 0),
            (∏ i : Fin r, ζ ^ (d i * b i).val) * ζ ^ ((-lam) * ∑ i : Fin r, b i).val := by
      intro lam
      rw [Finset.prod_univ_sum]
      have hdom :
          ∑ b ∈ Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (ZMod m)).filter (· ≠ 0)),
            ∏ i : Fin r, ζ ^ ((d i - lam) * b i).val =
          ∑ b ∈ (Finset.univ : Finset (Fin r → ZMod m)).filter (fun b => ∀ i, b i ≠ 0),
            ∏ i : Fin r, ζ ^ ((d i - lam) * b i).val := by
        apply Finset.sum_congr
        · ext b
          simp [Fintype.mem_piFinset, Finset.mem_filter]
        · intros; rfl
      rw [hdom]
      apply Finset.sum_congr rfl
      intro b _
      have hterm : ∀ i : Fin r,
          ζ ^ ((d i - lam) * b i).val = ζ ^ (d i * b i).val * ζ ^ ((-lam) * b i).val := by
        intro i
        rw [← zmod_root_pow_add hζ.pow_eq_one]
        have : (d i - lam) * b i = d i * b i + (-lam) * b i := by ring
        rw [this]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.mul_sum, zmod_root_pow_sum hζ.pow_eq_one]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin r → ZMod m,
        ∑ lam : ZMod m, (∏ i : Fin r, ζ ^ (d i * b i).val) * ζ ^ ((-lam) * ∑ i : Fin r, b i).val =
          (∏ i : Fin r, ζ ^ (d i * b i).val) *
            if (∑ i : Fin r, b i) = 0 then (m : ℂ) else 0 := by
      intro b
      rw [← Finset.mul_sum]
      congr 1
      have hreidx : ∑ lam : ZMod m, ζ ^ ((-lam) * ∑ i : Fin r, b i).val =
          ∑ lam : ZMod m, ζ ^ ((∑ i : Fin r, b i) * lam).val := by
        refine Fintype.sum_equiv (Equiv.neg (ZMod m)) _ _ ?_
        intro lam
        simp only [Equiv.neg_apply, mul_comm]
      rw [hreidx]
      exact zmod_sum_prim_root hζ (∑ i : Fin r, b i)
    simp_rw [hinner]
    rw [Finset.sum_div]
    have hfilt :
        ∑ b ∈ ((Finset.univ : Finset (Fin r → ZMod m)).filter (fun b => ∀ i, b i ≠ 0)).filter
            (fun b => ∑ i : Fin r, b i = 0),
          ∏ i : Fin r, ζ ^ (d i * b i).val =
        ∑ b ∈ (Finset.univ : Finset (Fin r → ZMod m)).filter (fun b => ∀ i, b i ≠ 0),
          ((∏ i : Fin r, ζ ^ (d i * b i).val) *
            if (∑ i : Fin r, b i) = 0 then (m : ℂ) else 0) / (m : ℂ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs with h0
      · field_simp [hmC]
      · simp
    rw [← hfilt, Finset.filter_filter]

theorem cm_h1_splits_into_2g_lines_proof
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (g : ℕ) (hdim : Module.finrank k V = 2 * g)
    (e : Fin (2 * g) → V →ₗ[k] V)
    (hidem : ∀ j, e j ∘ₗ e j = e j)
    (horth : ∀ i j, i ≠ j → e i ∘ₗ e j = 0)
    (hsum : ∑ j : Fin (2 * g), e j = LinearMap.id)
    (hnz : ∀ j, e j ≠ 0) :
    ∀ j : Fin (2 * g), Module.finrank k (LinearMap.range (e j)) = 1 := by
  have hge1 : ∀ j : Fin (2 * g), 1 ≤ Module.finrank k (LinearMap.range (e j)) := by
    intro j
    by_contra hlt
    have h0 : Module.finrank k (LinearMap.range (e j)) = 0 := by omega
    have hbot : LinearMap.range (e j) = ⊥ := Submodule.finrank_eq_zero.mp h0
    apply hnz j
    ext v
    have hv : e j v ∈ (⊥ : Submodule k V) := by
      rw [← hbot]
      exact ⟨v, rfl⟩
    simpa using hv
  let equiv : V ≃ₗ[k] (j : Fin (2 * g)) → LinearMap.range (e j) :=
    { toFun := fun v j => ⟨e j v, ⟨v, rfl⟩⟩
      map_add' := fun u v => by ext j; simp
      map_smul' := fun c v => by ext j; simp
      invFun := fun f => ∑ j : Fin (2 * g), (f j : V)
      left_inv := fun v => by
        have := LinearMap.congr_fun hsum v
        simpa [LinearMap.sum_apply] using this
      right_inv := fun f => by
        ext j
        change e j (∑ i : Fin (2 * g), (f i : V)) = (f j : V)
        rw [map_sum]
        have hterm : ∀ i : Fin (2 * g), e j (f i : V) = if i = j then (f j : V) else 0 := by
          intro i
          rcases (f i).2 with ⟨v, hv⟩
          rw [← hv]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            have := LinearMap.congr_fun (hidem i) v
            simpa [LinearMap.comp_apply, hv] using this
          · simp only [hij, ↓reduceIte]
            have := LinearMap.congr_fun (horth j i (Ne.symm hij)) v
            simpa [LinearMap.comp_apply] using this
        simp_rw [hterm]
        simp }
  have hsum_dim : ∑ j : Fin (2 * g), Module.finrank k (LinearMap.range (e j)) = 2 * g := by
    have h1 := LinearEquiv.finrank_eq equiv
    rw [hdim, Module.finrank_pi_fintype] at h1
    exact h1.symm
  intro j
  have hle : Module.finrank k (LinearMap.range (e j)) ≤ 1 := by
    have hrest : ∑ i ∈ Finset.univ.erase j, 1 ≤
        ∑ i ∈ Finset.univ.erase j, Module.finrank k (LinearMap.range (e i)) :=
      Finset.sum_le_sum (fun i _ => hge1 i)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at hrest
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i => Module.finrank k (LinearMap.range (e i))) (Finset.mem_univ j)
    omega
  exact le_antisymm hle (hge1 j)

theorem fermat_septic_jump_values_proof :
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 → septicDiffOrderAtInfty i = 6 - 2 * (i : ℤ) ∧
      0 ≤ septicDiffOrderAtInfty i) ∧
    (∀ i : ℤ, ((i - 7 : ℤ) : ZMod 7) = (i : ZMod 7)) ∧
    (∀ a : (ZMod 7)ˣ, septicJump a = 1 ↔
      (a⁻¹ : (ZMod 7)ˣ).val = 1 ∨ (a⁻¹ : (ZMod 7)ˣ).val = 2 ∨ (a⁻¹ : (ZMod 7)ˣ).val = 3) ∧
    septicJump 1 = 1 ∧
    septicJump septicUnit2 = 0 ∧
    septicUnit3 ^ 2 = septicUnit2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi3
    unfold septicDiffOrderAtInfty
    omega
  · intro i
    push_cast
    have h7 : (7 : ZMod 7) = 0 := by decide
    rw [h7, sub_zero]
  · decide
  · decide
  · decide
  · decide

theorem fermat_septic_beyond_imaginary_quadratic_proof
    {G : Type*} [Group G] (π_E : G →* (ZMod 7)ˣ) (hsurj : Function.Surjective π_E) :
    ¬ IsQuadraticGenerated (fun g : G => septicJump (π_E g)) := by
  rintro ⟨c, k, w, φ, f, hrep⟩
  rcases hsurj septicUnit3 with ⟨τ, hτ⟩
  set σ : G := τ ^ 2
  have hπσ : π_E σ = septicUnit2 := by
    change π_E (τ ^ 2) = septicUnit2
    rw [map_pow, hτ]
    decide
  have hφσ : ∀ r : Fin k, φ r σ = 1 := by
    intro r
    change φ r (τ ^ 2) = 1
    rw [map_pow]
    have hsq : ∀ x : Multiplicative (ZMod 2), x ^ 2 = 1 := by decide
    exact hsq (φ r τ)
  have h1 : septicJump (π_E 1) = c + ∑ r : Fin k, w r * f r 1 := by
    simpa [map_one] using hrep 1
  have h2 : septicJump (π_E σ) = c + ∑ r : Fin k, w r * f r 1 := by
    simpa [hφσ] using hrep σ
  have h1val : septicJump (π_E 1) = 1 := by
    rw [map_one]
    decide
  have h2val : septicJump (π_E σ) = 0 := by
    rw [hπσ]
    decide
  omega

theorem unshifted_critical_line_shift_proof (Lambda : ℂ → ℂ) (n : ℤ)
    (h : NonvanishingOffCriticalLine (fun s => Lambda (s + (n : ℂ) / 2))) :
    ∀ u : ℂ, u.re ≠ ((n : ℝ) + 1) / 2 → Lambda u ≠ 0 := by
  intro u hu
  have hs := h (u - (n : ℂ) / 2)
  have hre : (u - (n : ℂ) / 2).re ≠ 1 / 2 := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    intro heq
    apply hu
    linarith
  have hne := hs hre
  simpa [sub_add_cancel] using hne

end GrhAlgebraicWeil
