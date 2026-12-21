-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

namespace GrhAlgebraicWeil

open scoped Matrix

/-!
# Geometric Definitions for Section 4 (§4.1 Diagonal Hypersurfaces & §4.2 Fermat Septic)

Concrete definitions for:
- The diagonal hypersurface Euler characteristic formula `χ(m, k) = k + ((1 - m)^k - 1) / m`
  and its generating-function coefficient `m * ∑_{j=0}^{k-2} C(k, j) (-m)^(k-2-j)`.
- The finite diagonal group action `D = μ_m^r / μ_m` and its primitive character count
  indexed by tuples `b : Fin r → ZMod m` with `∀ i, b i ≠ 0` and `∑ i, b i = 0`.
- Potentially abelian representations (splitting into 1-dimensional characters over a
  finite-index subgroup), Kronecker tensor products, direct sums, commuting line
  idempotents, equivariant subquotients, and exact Tate-twisted fixed-subspace dimension
  `tateTwistedInvDim`.
- The Fermat septic (`x^7 + y^7 = 1`, `E = ℚ(ζ_7)`) regular differentials
  `ω_i = x^(i-1) y^(i-7) dx` (`i = 1, 2, 3`), their order at infinity, and the
  filtration jump function derived directly from the differential eigenvalue matching
  `∃ i ∈ {1, 2, 3}, a * i ≡ 1 (mod 7)`.
-/

/-! ## 1. §4.1 Diagonal hypersurfaces & potentially abelian splitting -/

/-- Exact rational Euler characteristic formula `k + ((1 - m)^k - 1) / m` for a coordinate
block of size `k` in a degree-`m` diagonal hypersurface (§4.1). -/
def diagBlockEulerQ (m k : ℕ) : ℚ :=
  (k : ℚ) + (((1 - (m : ℤ)) ^ k - 1 : ℤ) : ℚ) / (m : ℚ)

/-- Generating-function coefficient of `z^(k-2)` in `m (1 + z)^k / (1 + m z)` for `k ≥ 2`. -/
def diagEulerGenCoeff (m k : ℕ) : ℤ :=
  (m : ℤ) * ∑ j ∈ Finset.range (k - 1), (Nat.choose k j : ℤ) * (-(m : ℤ)) ^ (k - 2 - j)

/-- Multiplicity `k_λ = #{i : Fin r | d i = λ}` of an `m`-th root `λ` in a tuple `d`. -/
def blockCount {r m : ℕ} (d : Fin r → ZMod m) (lam : ZMod m) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => d i = lam)).card

/-- Primitive middle-cohomology character sum for `d ∈ (ℤ/mℤ)^r` evaluated via a primitive
`m`-th root of unity `ζ : ℂ`:
`∑_{b : Fin r → ZMod m, (∀ i, b i ≠ 0) ∧ ∑ b_i = 0} ∏_i ζ^(d_i * b_i)`. -/
noncomputable def diagPrimitiveCharSum {r m : ℕ} [NeZero m] (ζ : ℂ) (d : Fin r → ZMod m) : ℂ :=
  ∑ b ∈ (Finset.univ : Finset (Fin r → ZMod m)).filter
      (fun b => (∀ i, b i ≠ 0) ∧ ∑ i : Fin r, b i = 0),
    ∏ i : Fin r, ζ ^ ((d i * b i).val)

/-- Geometric Lefschetz trace expression `((-1)^(r-2) / m) * ∑_{λ : ZMod m} (1 - m)^(k_λ)`. -/
noncomputable def diagLefschetzPrimitiveTrace {r m : ℕ} [NeZero m] (d : Fin r → ZMod m) : ℂ :=
  (((-1 : ℂ) ^ (r - 2)) / (m : ℂ)) *
    ∑ lam : ZMod m, (1 - (m : ℂ)) ^ (blockCount d lam)

/-- Dual (contragredient) matrix homomorphism `g ↦ (ρ g⁻¹)ᵀ`. -/
def dualMatrixHom {G k ι : Type*} [Group G] [CommRing k] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι k) : G →* Matrix ι ι k where
  toFun := fun g => (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' := fun x y => by simp [mul_inv_rev, Matrix.transpose_mul]

/-- Kronecker tensor product homomorphism `g ↦ ρ₁(g) ⊗ ρ₂(g)`. -/
def tensorMatrixHom {G k ι₁ ι₂ : Type*} [Group G] [CommRing k]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : G →* Matrix ι₁ ι₁ k) (ρ₂ : G →* Matrix ι₂ ι₂ k) :
    G →* Matrix (ι₁ × ι₂) (ι₁ × ι₂) k where
  toFun := fun g => Matrix.kroneckerMap (· * ·) (ρ₁ g) (ρ₂ g)
  map_one' := by simp
  map_mul' := fun x y => by simp [Matrix.mul_kronecker_mul]

/-- Block-diagonal direct sum homomorphism `g ↦ ρ₁(g) ⊕ ρ₂(g)`. -/
def directSumMatrixHom {G k ι₁ ι₂ : Type*} [Group G] [CommRing k]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ₁ : G →* Matrix ι₁ ι₁ k) (ρ₂ : G →* Matrix ι₂ ι₂ k) :
    G →* Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) k where
  toFun := fun g => Matrix.fromBlocks (ρ₁ g) 0 0 (ρ₂ g)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' := fun x y => by simp [Matrix.fromBlocks_multiply]

/-- A finite-dimensional representation of `G` over a field `k` is potentially abelian
if over some finite-index subgroup `H ≤ G` it splits as a direct sum of `1`-dimensional
character lines (equivalently, its restriction to `H` is diagonalizable into a tuple
of characters `ι → (H →* k)`). -/
def IsPotentiallyAbelian {G k ι : Type*} [Group G] [Field k] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι k) : Prop :=
  ∃ (H : Subgroup G), H.FiniteIndex ∧
    ∃ (P : (Matrix ι ι k)ˣ) (χ : ι → H →* k),
      ∀ h : H, (P : Matrix ι ι k) * ρ h.1 * P.inv =
        Matrix.diagonal (fun i => χ i h)

/-- Over a finite-index subgroup `H ≤ G`, `ρ` commutes with a family of pairwise orthogonal
nonzero idempotent linear endomorphisms summing to `id` whose ranges are `1`-dimensional
lines (as proved by `cm_h1_splits_into_2g_lines` for CM `H^1` and by the diagonal group
`D = μ_m^r / μ_m` primitive character decomposition for smooth diagonal hypersurfaces). -/
def HasCommutingLineIdempotents {G k ι : Type*} [Group G] [Field k]
    [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι k) : Prop :=
  ∃ (H : Subgroup G), H.FiniteIndex ∧
    ∃ e : ι → (ι → k) →ₗ[k] (ι → k),
      (∀ j, e j ∘ₗ e j = e j) ∧
      (∀ i j, i ≠ j → e i ∘ₗ e j = 0) ∧
      (∑ j : ι, e j = LinearMap.id) ∧
      (∀ j, e j ≠ 0) ∧
      (∀ (h : H) (j : ι) (v : ι → k), e j (ρ h.1 *ᵥ v) = ρ h.1 *ᵥ e j v)

/-- `σ` is a `G`-equivariant subquotient of `ρ`: there exist `G`-invariant subspaces
`W₂ ≤ W₁ ≤ (ι₁ → k)` and a `k`-linear equivalence `(W₁ ⧸ W₂.comap W₁.subtype) ≃ₗ[k] (ι₂ → k)`
intertwining the induced `G`-action with `σ` (covering subrepresentations, quotients,
equivariant reindexings/isomorphisms, and pure subquotients). -/
def IsEquivariantSubquotient {G k ι₁ ι₂ : Type*} [Group G] [Field k]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (ρ : G →* Matrix ι₁ ι₁ k) (σ : G →* Matrix ι₂ ι₂ k) : Prop :=
  ∃ (W₁ W₂ : Submodule k (ι₁ → k)) (_ : W₂ ≤ W₁)
    (hW₁ : ∀ (g : G) (v : ι₁ → k), v ∈ W₁ → ρ g *ᵥ v ∈ W₁)
    (_ : ∀ (g : G) (v : ι₁ → k), v ∈ W₂ → ρ g *ᵥ v ∈ W₂)
    (e : (W₁ ⧸ W₂.comap W₁.subtype) ≃ₗ[k] (ι₂ → k)),
    ∀ (g : G) (v : W₁),
      σ g *ᵥ e (Submodule.Quotient.mk v) =
        e (Submodule.Quotient.mk ⟨ρ g *ᵥ v.1, hW₁ g v.1 v.2⟩)

/-- Power `g ↦ (χ g) ^ k` of a unit-valued character `χ : G →* ℂˣ`. -/
def unitCharZPow {G : Type*} [Group G] (χ : G →* ℂˣ) (k : ℤ) : G →* ℂˣ where
  toFun := fun g => (χ g) ^ k
  map_one' := by simp
  map_mul' := fun x y => by simp [mul_zpow]

/-- Scalar twist `g ↦ (χ g : ℂ) • ρ g` of a complex matrix representation. -/
def twistByUnitChar {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι ℂ) (χ : G →* ℂˣ) : G →* Matrix ι ι ℂ where
  toFun := fun g => (χ g : ℂ) • ρ g
  map_one' := by simp
  map_mul' := fun x y => by
    simp only [map_mul, Units.val_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    rw [mul_comm (χ x : ℂ) (χ y : ℂ)]

/-- The actual `ℂ`-subspace of `G`-invariant vectors `V^G = {v | ∀ g, ρ(g) v = v}`. -/
def fixedSubspace {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ g : G, ρ g *ᵥ v = v}
  add_mem' := fun {u v} hu hv g => by rw [Matrix.mulVec_add, hu g, hv g]
  zero_mem' := fun g => Matrix.mulVec_zero (ρ g)
  smul_mem' := fun c {v} hv g => by rw [Matrix.mulVec_smul, hv g]

/-- Exact Tate-twisted invariant dimension `dim_ℂ (ρ(k))^G` computed directly from the
actual twisted matrix action `g ↦ (tateChar g)^k • ρ(g)`. For `k = 0`, `(tateChar g)^0 = 1`
identically by `zpow_zero`. -/
noncomputable def tateTwistedInvDim {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι ℂ) (tateChar : G →* ℂˣ) (k : ℤ) : ℕ :=
  Module.finrank ℂ (fixedSubspace (twistByUnitChar ρ (unitCharZPow tateChar k)))

/-! ## 2. §4.2 Fermat septic differentials & filtration jump obstruction -/

/-- The order at infinity of the differential `ω_i = x^(i-1) y^(i-7) dx` on `x^7 + y^7 = 1`,
computed from `v_∞(x) = v_∞(y) = -1` and `v_∞(dx) = -2`:
`-(i - 1) - (i - 7) - 2 = 6 - 2i`. -/
def septicDiffOrderAtInfty (i : ℕ) : ℤ :=
  -(((i : ℤ) - 1) + ((i : ℤ) - 7) + 2)

/-- The filtration jump function on `(ℤ/7ℤ)ˣ` DERIVED DIRECTLY from the three regular
differentials `ω_i = x^(i-1) y^(i-7) dx` (`i = 1, 2, 3`, having scaling eigenvalues `ξ^(a*i)`
at embedding `j(ζ_7) = ξ^a`): jump is `1` iff one of `ω_1, ω_2, ω_3` has eigenvalue `ξ^1`
on the selected line (i.e. `a * i ≡ 1 mod 7`), and `0` otherwise. -/
def septicJump (a : (ZMod 7)ˣ) : ℤ :=
  if ∃ i : Fin 3, (a : ZMod 7) * ((i.val + 1 : ℕ) : ZMod 7) = 1
  then 1 else 0

/-- The unit `2 ∈ (ℤ/7ℤ)ˣ` (with inverse `4`). -/
def septicUnit2 : (ZMod 7)ˣ :=
  Units.mkOfMulEqOne (2 : ZMod 7) (4 : ZMod 7) rfl

/-- The generator `3 ∈ (ℤ/7ℤ)ˣ` (with inverse `5` and `3^2 = 2`). -/
def septicUnit3 : (ZMod 7)ˣ :=
  Units.mkOfMulEqOne (3 : ZMod 7) (5 : ZMod 7) rfl

/-- A function `J : G → ℤ` on a Galois group `G` is generated by quadratic-subfield
pullbacks (imaginary quadratic geometric lines), Tate powers, and finite characters
if it equals a constant plus a finite `ℤ`-linear combination of functions factoring
through homomorphisms `G →* Multiplicative (ZMod 2)` (groups of exponent dividing `2`). -/
def IsQuadraticGenerated {G : Type*} [Group G] (J : G → ℤ) : Prop :=
  ∃ (c : ℤ) (k : ℕ) (w : Fin k → ℤ) (φ : Fin k → G →* Multiplicative (ZMod 2))
    (f : Fin k → Multiplicative (ZMod 2) → ℤ),
    ∀ g : G, J g = c + ∑ r : Fin k, w r * f r (φ r g)

end GrhAlgebraicWeil
