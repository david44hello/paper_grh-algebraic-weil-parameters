-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

namespace GrhAlgebraicWeil

open scoped Topology Matrix ENNReal BigOperators
open Filter MeasureTheory

/-! ## 1. Analytic properties: entireness, order at most one, poles, critical line -/

/-- A complex function is entire if it is complex-differentiable everywhere on `ℂ`. -/
def Entire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f

/-- An entire (or globally defined) function has order at most one if for every `ε > 0`
there is `C > 0` with `‖f s‖ ≤ C * exp (‖s‖ ^ (1 + ε))` for all `s : ℂ`. -/
def OrderAtMostOne (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖f s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

/-- An entire function is nonvanishing off the critical line `Re s = 1/2`. -/
def NonvanishingOffCriticalLine (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s.re ≠ 1 / 2 → f s ≠ 0

/-- A meromorphic completion (possibly having poles at `0` and `1`) has no zeros off
the critical line `Re s = 1/2` away from `{0, 1}` (without inspecting arbitrary
totalized values assigned at poles). -/
def NonvanishingOffCriticalLineAwayFromEndpoints (f : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, s.re ≠ 1 / 2 → s ≠ 0 → s ≠ 1 → f s ≠ 0

/-- A function `f` has exact Laurent order `m : ℤ` at `s₀ : ℂ` (positive `m` for zeros,
`0` for a regular nonzero value, negative `m` for poles of order `-m`), with its value
at `s₀` matching the analytic continuation whenever `0 ≤ m`. -/
def HasLaurentOrderAt (f : ℂ → ℂ) (s₀ : ℂ) (m : ℤ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g s₀ ∧ g s₀ ≠ 0 ∧
    (∀ᶠ s in nhdsWithin s₀ {s₀}ᶜ, f s = (s - s₀) ^ m * g s) ∧
    (0 ≤ m → f s₀ = (0 : ℂ) ^ m.toNat * g s₀)

/-- `f` has a pole of exact order `e : ℕ` at `s₀` (with `e = 0` denoting a regular
nonzero value, matching Theorem 1.1). -/
def HasPoleOrderAt (f : ℂ → ℂ) (s₀ : ℂ) (e : ℕ) : Prop :=
  HasLaurentOrderAt f s₀ (-(e : ℤ))

/-- `f` is holomorphic away from `{0, 1}` and has poles of exact order `e` at `0` and `1`
(with `e = 0` denoting regular nonzero values at `0` and `1`). -/
def OnlyEndpointPolesOfOrder (f : ℂ → ℂ) (e : ℕ) : Prop :=
  (∀ s : ℂ, s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ f s) ∧
  HasPoleOrderAt f 0 e ∧
  HasPoleOrderAt f 1 e

/-- Archimedean real Gamma factor `Γ_ℝ(s) = π^(-s/2) Γ(s/2)`. -/
noncomputable def gammaR (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)

/-- Archimedean complex Gamma factor `Γ_ℂ(s) = 2 (2π)^(-s) Γ(s)`. -/
noncomputable def gammaC (s : ℂ) : ℂ :=
  2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s

/-- Finite local Euler factor `∏_j (1 - α_j q^(-s))⁻¹` for unitary eigenvalues `α_j`
and residue cardinality `q > 1`. -/
noncomputable def localEulerFactor {n : ℕ} (q : ℝ) (α : Fin n → ℂ) (s : ℂ) : ℂ :=
  (∏ j : Fin n, (1 - α j * (q : ℂ) ^ (-s)))⁻¹

/-! ## 2. Centralizer subalgebra on `g` complex planes (§2) -/

/-- The `ℝ`-subalgebra of `Fin g → Module.End ℝ ℂ` consisting of diagonal `ℝ`-linear
operators on `g` real planes commuting with the complex structure `z ↦ I * z` on each plane. -/
def complexPlaneCentralizer (g : ℕ) : Subalgebra ℝ (Fin g → Module.End ℝ ℂ) where
  carrier := {f | ∀ (i : Fin g) (z : ℂ), f i (Complex.I * z) = Complex.I * f i z}
  mul_mem' := by
    intro f₁ f₂ h₁ h₂ i z
    change f₁ i (f₂ i (Complex.I * z)) = Complex.I * f₁ i (f₂ i z)
    rw [h₂, h₁]
  one_mem' := by
    intro i z
    rfl
  add_mem' := by
    intro f₁ f₂ h₁ h₂ i z
    change f₁ i (Complex.I * z) + f₂ i (Complex.I * z) = Complex.I * (f₁ i z + f₂ i z)
    rw [h₁, h₂, mul_add]
  zero_mem' := by
    intro i z
    simp
  algebraMap_mem' := by
    intro r i z
    change r • (Complex.I * z) = Complex.I * (r • z)
    rw [Algebra.mul_smul_comm]

/-! ## 3. Compact group models, return elements, and monomial projections -/

/-- A group surjection `label : H →* Γ` with subgroup `Γ_K ≤ Γ` and preimage `H_K`. -/
structure GroupSurjection (H Γ : Type*) [Group H] [Group Γ] where
  label : H →* Γ
  surj : Function.Surjective label
  Γ_K : Subgroup Γ

/-- The preimage subgroup `H_K = label⁻¹(Γ_K)` of `H`. -/
def GroupSurjection.H_K {H Γ : Type*} [Group H] [Group Γ]
    (S : GroupSurjection H Γ) : Subgroup H :=
  S.Γ_K.comap S.label

/-- The left coset space `I = Γ / Γ_K`. -/
abbrev CosetSpace {Γ : Type*} [Group Γ] (Γ_K : Subgroup Γ) : Type _ :=
  Γ ⧸ Γ_K

/-- The cycle return element `h_v = xL⁻¹ h_p^f xL` of Proposition 2.1. -/
def returnElem {H : Type*} [Group H] (h_p : H) (f : ℕ) (xL : H) : H :=
  xL⁻¹ * h_p ^ f * xL

/-- `f` is the exact minimal orbit length of `a` on coset `t` (`0 < f`, `a^f • t = t`,
and `a^k • t ≠ t` for `0 < k < f`). -/
def IsExactCycleLen {Γ : Type*} [Group Γ] {Γ_K : Subgroup Γ}
    (a : Γ) (t : CosetSpace Γ_K) (f : ℕ) : Prop :=
  0 < f ∧ a ^ f • t = t ∧ ∀ k : ℕ, 0 < k → k < f → a ^ k • t ≠ t

/-- A unitary character of a group `G` is a group homomorphism `G →* ℂ` with modulus `1`. -/
structure UnitaryChar (G : Type*) [Group G] where
  toFun : G →* ℂ
  norm_eq_one : ∀ g : G, ‖toFun g‖ = 1

/-- A continuous unitary character of a topological group `G`. -/
structure ContinuousUnitaryChar (G : Type*) [Group G] [TopologicalSpace G]
    extends UnitaryChar G where
  continuous_toFun : Continuous toFun

/-- Elements of the monomial matrix group attached to a finite group `Γ`, a subgroup `Γ_K ≤ Γ`,
and an index set `ι` of CM lines: pairs `(a, u)` acting on copy `i` by
`e_t ↦ u i t • e_{a • t}` with `|u i t| = 1`. -/
@[ext]
structure MonomialElem (Γ : Type*) [Group Γ] (Γ_K : Subgroup Γ) (ι : Type*) where
  label : Γ
  phase : ι → CosetSpace Γ_K → ℂ
  norm_phase : ∀ i t, ‖phase i t‖ = 1

/-- Multiplication in the monomial group: `(a₁, u₁) * (a₂, u₂)` acts by
`e_t ↦ u₂(t) e_{a₂ t} ↦ u₁(a₂ t) u₂(t) e_{a₁ a₂ t}`. -/
def MonomialElem.mul {Γ : Type*} [Group Γ] {Γ_K : Subgroup Γ} {ι : Type*}
    (g₁ g₂ : MonomialElem Γ Γ_K ι) : MonomialElem Γ Γ_K ι where
  label := g₁.label * g₂.label
  phase := fun i t => g₁.phase i (g₂.label • t) * g₂.phase i t
  norm_phase := by
    intro i t
    rw [norm_mul, g₁.norm_phase, g₂.norm_phase, mul_one]

/-- Identity element of the monomial group. -/
def MonomialElem.one {Γ : Type*} [Group Γ] {Γ_K : Subgroup Γ} {ι : Type*} :
    MonomialElem Γ Γ_K ι where
  label := 1
  phase := fun _ _ => 1
  norm_phase := fun _ _ => norm_one

/-- Inverse element in the monomial group. -/
noncomputable def MonomialElem.inv {Γ : Type*} [Group Γ] {Γ_K : Subgroup Γ} {ι : Type*}
    (g : MonomialElem Γ Γ_K ι) : MonomialElem Γ Γ_K ι where
  label := g.label⁻¹
  phase := fun i t => (g.phase i (g.label⁻¹ • t))⁻¹
  norm_phase := by
    intro i t
    rw [norm_inv, g.norm_phase, inv_one]

noncomputable instance {Γ : Type*} [Group Γ] {Γ_K : Subgroup Γ} {ι : Type*} :
    Group (MonomialElem Γ Γ_K ι) where
  mul := MonomialElem.mul
  one := MonomialElem.one
  inv := MonomialElem.inv
  mul_assoc := fun a b c => by
    ext i t
    · exact mul_assoc a.label b.label c.label
    · change (a.phase i (b.label • (c.label • t)) * b.phase i (c.label • t)) * c.phase i t =
        a.phase i ((b.label * c.label) • t) * (b.phase i (c.label • t) * c.phase i t)
      rw [mul_smul, mul_assoc]
  one_mul := fun a => by
    ext i t
    · exact one_mul a.label
    · change 1 * a.phase i t = a.phase i t
      exact one_mul _
  mul_one := fun a => by
    ext i t
    · exact mul_one a.label
    · change a.phase i ((1 : Γ) • t) * 1 = a.phase i t
      rw [one_smul, mul_one]
  inv_mul_cancel := fun a => by
    ext i t
    · exact inv_mul_cancel a.label
    · change (a.phase i (a.label⁻¹ • (a.label • t)))⁻¹ * a.phase i t = 1
      rw [inv_smul_smul]
      have hne : a.phase i t ≠ 0 := by
        intro h0
        have := a.norm_phase i t
        rw [h0, norm_zero] at this
        norm_num at this
      exact inv_mul_cancel₀ hne

/-- Cycle product `∏_{k=0}^{f-1} u_{i, a^k • t}` of Theorem 2.2. -/
def cycleProduct {Γ : Type*} [Group Γ] {Γ_K : Subgroup Γ} {ι : Type*}
    (g : MonomialElem Γ Γ_K ι) (i : ι) (t : CosetSpace Γ_K) (f : ℕ) : ℂ :=
  ∏ k ∈ Finset.range f, g.phase i ((g.label ^ k) • t)

/-- Choice of lifts `rL : Γ / Γ_K → H` of coset representatives along `S.label : H →* Γ`. -/
structure CosetLifts {H Γ : Type*} [Group H] [Group Γ] (S : GroupSurjection H Γ) where
  lift : CosetSpace S.Γ_K → H
  label_mk : ∀ t : CosetSpace S.Γ_K, (S.label (lift t) : CosetSpace S.Γ_K) = t

/-- The cocycle element `rL(a • t)⁻¹ * h * rL(t)` lies in `H_K`. -/
lemma cocycle_mem_HK {H Γ : Type*} [Group H] [Group Γ]
    (S : GroupSurjection H Γ) (L : CosetLifts S) (h : H) (t : CosetSpace S.Γ_K) :
    (L.lift (S.label h • t))⁻¹ * h * L.lift t ∈ S.H_K := by
  change S.label ((L.lift (S.label h • t))⁻¹ * h * L.lift t) ∈ S.Γ_K
  rw [map_mul, map_mul, map_inv]
  have h3 : (S.label (L.lift (S.label h • t)) : CosetSpace S.Γ_K) =
      ((S.label h * S.label (L.lift t) : Γ) : CosetSpace S.Γ_K) :=
    calc (S.label (L.lift (S.label h • t)) : CosetSpace S.Γ_K)
        = S.label h • t := L.label_mk (S.label h • t)
      _ = S.label h • (S.label (L.lift t) : CosetSpace S.Γ_K) := by rw [L.label_mk t]
      _ = ((S.label h * S.label (L.lift t) : Γ) : CosetSpace S.Γ_K) := rfl
  rw [QuotientGroup.eq] at h3
  simpa [mul_assoc] using h3

/-- The monomial projection `π : H → MonomialElem Γ Γ_K ι` induced by characters `λ_i`
on `H_K` and coset lifts `L` (proof of Theorem 2.2). -/
def monomialProj {H Γ : Type*} [Group H] [Group Γ] {ι : Type*}
    (S : GroupSurjection H Γ) (L : CosetLifts S)
    (lam : ι → UnitaryChar S.H_K) (h : H) : MonomialElem Γ S.Γ_K ι where
  label := S.label h
  phase := fun i t => (lam i).toFun ⟨(L.lift (S.label h • t))⁻¹ * h * L.lift t,
    cocycle_mem_HK S L h t⟩
  norm_phase := fun i _ => (lam i).norm_eq_one _

/-- The actual family of real-affine functions of the real and imaginary matrix entries
of `MonomialElem Γ Γ_K ι` (where copy `i` has `(r, t)` entry `g.phase i t` when
`g.label • t = r` and `0` otherwise) and the regular representation of `Γ` (Theorem 2.2). -/
def AffMonomial (Γ : Type*) [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (Γ_K : Subgroup Γ) [Fintype (CosetSpace Γ_K)] [DecidableEq (CosetSpace Γ_K)]
    (ι : Type*) [Fintype ι] :
    Set (MonomialElem Γ Γ_K ι → ℝ) :=
  {l | ∃ (c₀ : ℝ) (a b : ι → CosetSpace Γ_K → CosetSpace Γ_K → ℝ) (c_reg : Γ → ℝ),
    ∀ g : MonomialElem Γ Γ_K ι,
      l g = c₀ +
        ∑ i : ι, ∑ r : CosetSpace Γ_K, ∑ t : CosetSpace Γ_K,
          (if g.label • t = r then a i r t * (g.phase i t).re + b i r t * (g.phase i t).im else 0) +
        ∑ γ : Γ, if g.label = γ then c_reg γ else 0}

/-- Concrete union of topological measure supports of the retained random draws `h_p`
on `H`: `⋃_{p retained} supp(ν.map (h_p p))` (cannot be replaced by an unrelated `Set.univ`). -/
def lawSupportUnion {H Prime Ω : Type*} [TopologicalSpace H] [MeasurableSpace H]
    [MeasurableSpace Ω] (ν : Measure Ω) (retained : Prime → Prop)
    (h_p : Prime → Ω → H) : Set H :=
  ⋃ (p : Prime) (_ : retained p),
    {x : H | ∀ U : Set H, IsOpen U → x ∈ U → 0 < (ν.map (h_p p)) U}

/-- Finite product of omitted local factors on `Re s > 0`: finitely many finite places
with unitary eigenvalues on full tensor inertia invariants `T^{I_v}` (`q_v > 1`),
finitely many real places (`Γ_ℝ(s + δ_i)`, `δ_i ∈ {0, 1}`), finitely many complex places
(`Γ_ℂ(s + |m_j|/2)`), and an optional entire nonvanishing exponential conductor factor. -/
structure OmittedLocalFactors where
  nFin : ℕ
  qFin : Fin nFin → ℝ
  qFin_gt_one : ∀ i, 1 < qFin i
  dimFin : Fin nFin → ℕ
  eigFin : ∀ i, Fin (dimFin i) → ℂ
  eigFin_unitary : ∀ i j, ‖eigFin i j‖ = 1
  nReal : ℕ
  deltaReal : Fin nReal → ℕ
  deltaReal_valid : ∀ i, deltaReal i = 0 ∨ deltaReal i = 1
  nComplex : ℕ
  mComplex : Fin nComplex → ℤ
  expUnit : ℂ → ℂ
  expUnit_entire : Entire expUnit
  expUnit_ne_zero : ∀ s, expUnit s ≠ 0

/-- The evaluated product `E_S(s)` of all omitted local factors. -/
noncomputable def OmittedLocalFactors.eval (F : OmittedLocalFactors) (s : ℂ) : ℂ :=
  F.expUnit s *
    (∏ i : Fin F.nFin, localEulerFactor (F.qFin i) (F.eigFin i) s) *
    (∏ i : Fin F.nReal, gammaR (s + (F.deltaReal i : ℂ))) *
    (∏ i : Fin F.nComplex, gammaC (s + ((|F.mComplex i| : ℤ) : ℂ) / 2))

/-! ## 3b. Concrete Euler logarithmic-derivative series and smoothed prime-power sum (§3.3–3.4) -/

/-- Exact smoothed prime-power sum `P_α(X) = ∑_{y < X} (X - y)(log q_v) b(v, j) e^{-(1/2+iα)y}`
with `y = j log q_v`, defined directly from `retainedPlace`, `placeNorm`, and `traceCoeff`. -/
noncomputable def smoothedPrimeSum {Place : Type*}
    (retainedPlace : Place → Prop) (placeNorm : Place → ℕ)
    (traceCoeff : Place → ℕ → ℂ) (α X : ℝ) : ℂ :=
  ∑' p : {p : Place × ℕ+ //
      retainedPlace p.1 ∧ ((p.2 : ℕ) : ℝ) * Real.log (placeNorm p.1 : ℝ) < X},
    (((X - ((p.1.2 : ℕ) : ℝ) * Real.log (placeNorm p.1.1 : ℝ)) : ℝ) : ℂ) *
      ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) *
      traceCoeff p.1.1 (p.1.2 : ℕ) *
      Complex.exp (-(1 / 2 + Complex.I * (α : ℂ)) *
        (((p.1.2 : ℕ) : ℝ) * Real.log (placeNorm p.1.1 : ℝ) : ℂ))

/-- Exact Euler logarithmic-derivative Dirichlet series
`∑_{v ∉ S, j ≥ 1} (log q_v) b(v, j) q_v^{-js}` on `Re s > 1`, defined directly from
`retainedPlace`, `placeNorm`, and `traceCoeff`. -/
noncomputable def eulerLogDerivSeries {Place : Type*}
    (retainedPlace : Place → Prop) (placeNorm : Place → ℕ)
    (traceCoeff : Place → ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' p : {p : Place × ℕ+ // retainedPlace p.1},
    ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) *
      traceCoeff p.1.1 (p.1.2 : ℕ) *
      ((placeNorm p.1.1 : ℂ) ^ (-((p.1.2 : ℕ) : ℂ) * s))

/-! ## 4. Disjoint-band profiles, clip shapes, and concrete Haar/Lebesgue integrals -/

/-- The clip function `clip(s) = min(1, max(0, s))` of Theorem 2.2. -/
def clip (s : ℝ) : ℝ :=
  min 1 (max 0 s)

/-- Admitted shapes on a group `G` relative to a family `Aff` of real-affine functions:
constants `0`, `1`, and clipped affine thresholds `clip (l x - r)`. -/
inductive AdmittedShape {G : Type*} (Aff : Set (G → ℝ)) : (G → ℝ) → Prop where
  | zero : AdmittedShape Aff (fun _ => 0)
  | one : AdmittedShape Aff (fun _ => 1)
  | clipAffine {l : G → ℝ} (hl : l ∈ Aff) (r : ℝ) :
      AdmittedShape Aff (fun x => clip (l x - r))

/-- Single band profile `e^(-T/2) * 1_{[T, T+d)}(t) * f(x)`. -/
noncomputable def bandProfile {G : Type*} (T d : ℝ) (f : G → ℝ) (t : ℝ) (x : G) : ℝ :=
  Real.exp (-T / 2) * (Set.Ico T (T + d)).indicator (fun _ => f x) t

/-- Sum of profiles over a finite family of bands. -/
noncomputable def sumBandProfile {G : Type*} {m : ℕ}
    (T : Fin m → ℝ) (d : ℝ) (f : Fin m → G → ℝ) (t : ℝ) (x : G) : ℝ :=
  ∑ i : Fin m, bandProfile (T i) d (f i) t x

/-- A family of starting points `T` has pairwise disjoint bands `[T i, T i + d)`. -/
def DisjointBands {κ : Type*} (T : κ → ℝ) (d : ℝ) : Prop :=
  Pairwise (fun i j => Disjoint (Set.Ico (T i) (T i + d)) (Set.Ico (T j) (T j + d)))

/-- Concrete mass integral `A(P) = ∫∫ P(t, x) dt dx` on `(ℝ × G, dt ⊗ μ)`. -/
noncomputable def profileMass {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (P : ℝ → G → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ∫⁻ x : G, ENNReal.ofReal (P t x) ∂μ

/-- Concrete exponential moment `B(P) = ∫∫ e^t P(t, x) dt dx` on `(ℝ × G, dt ⊗ μ)`. -/
noncomputable def profileMoment {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (P : ℝ → G → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) * (∫⁻ x : G, ENNReal.ofReal (P t x) ∂μ)

/-- Concrete multi-power correlation `R(P) = ∑_{p, j ≥ 1} (log p) ∫ e^t P(t, x) E[P(t + j log p, x g_p^j)] dt dx`. -/
noncomputable def profileCorr {G Prime Ω : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableSpace Ω]
    (μ : Measure G) (ν : Measure Ω)
    (retained : Prime → Prop) (primeNorm : Prime → ℕ)
    (g_p : Prime → Ω → G) (P : ℝ → G → ℝ) : ℝ≥0∞ :=
  ∑' p : {p : Prime // retained p},
    ENNReal.ofReal (Real.log (primeNorm p.1 : ℝ)) *
      ∑' j : ℕ+,
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
          (∫⁻ x : G, ENNReal.ofReal (P t x) *
            (∫⁻ ω : Ω,
              ENNReal.ofReal (P (t + ((j : ℕ) : ℝ) * Real.log (primeNorm p.1 : ℝ))
                (x * (g_p p.1 ω) ^ (j : ℕ))) ∂ν) ∂μ)

/-- Concrete first-power correlation `R₁(P)` keeping only `j = 1` (von Liechtenstein Hypothesis 1). -/
noncomputable def profileCorr1 {G Prime Ω : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableSpace Ω]
    (μ : Measure G) (ν : Measure Ω)
    (retained : Prime → Prop) (primeNorm : Prime → ℕ)
    (g_p : Prime → Ω → G) (P : ℝ → G → ℝ) : ℝ≥0∞ :=
  ∑' p : {p : Prime // retained p},
    ENNReal.ofReal (Real.log (primeNorm p.1 : ℝ)) *
      ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp t) *
        (∫⁻ x : G, ENNReal.ofReal (P t x) *
          (∫⁻ ω : Ω,
            ENNReal.ofReal (P (t + Real.log (primeNorm p.1 : ℝ)) (x * g_p p.1 ω)) ∂ν) ∂μ)

/-! ## 5. Matrix representations and invariants (§3.3) -/

/-- A finite-dimensional complex matrix representation of a group `G`. -/
structure MatrixRep (G : Type*) [Group G] (d : ℕ) where
  toFun : G →* Matrix (Fin d) (Fin d) ℂ

/-- Dual (contragredient) representation `ρ^∨(g) = (ρ(g⁻¹))ᵀ`. -/
def MatrixRep.dual {G : Type*} [Group G] {d : ℕ} (ρ : MatrixRep G d) : MatrixRep G d where
  toFun :=
    { toFun := fun g => (ρ.toFun g⁻¹)ᵀ
      map_one' := by simp
      map_mul' := by
        intro x y
        simp [mul_inv_rev, Matrix.transpose_mul] }

/-- Twist of a matrix representation by a scalar character `λ : G →* ℂ`. -/
def MatrixRep.twist {G : Type*} [Group G] {d : ℕ}
    (ρ : MatrixRep G d) (lam : G →* ℂ) : MatrixRep G d where
  toFun :=
    { toFun := fun g => lam g • ρ.toFun g
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [map_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
        rw [mul_comm (lam x) (lam y)] }

/-- Pullback of a matrix representation along a group homomorphism `φ : H →* G`. -/
def MatrixRep.comp {H G : Type*} [Group H] [Group G] {d : ℕ}
    (ρ : MatrixRep G d) (φ : H →* G) : MatrixRep H d where
  toFun := ρ.toFun.comp φ

/-- A representation `U` of `G` has no nonzero `G`-invariant vectors (`U^G = 0`). -/
def HasNoInvariants {G : Type*} [Group G] {d : ℕ} (U : MatrixRep G d) : Prop :=
  ∀ v : Fin d → ℂ, (∀ g : G, U.toFun g *ᵥ v = v) → v = 0

end GrhAlgebraicWeil
