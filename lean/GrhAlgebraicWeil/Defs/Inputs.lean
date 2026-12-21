-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import GrhAlgebraicWeil.Defs.Basic
public import GrhAlgebraicWeil.Defs.Geometry

@[expose] public section

namespace GrhAlgebraicWeil

open scoped Topology ENNReal BigOperators Matrix
open Filter MeasureTheory

/-!
# Explicit Typed Hypotheses for Cited Outside Inputs

Every outside published or posted result enters here as an explicit typed structure
preserving its exact published scope and bibliographic citation:

- `CMMarkingData` / `CMMarkingVerified`: Indexed CM algebra polarization & centralizer
  data with anti-invariant `β` (`conj β = -β`) and two-variable nondegeneracy of
  `tr(β x conj y)`, whose verified self-adjointness and centralizer equality feed
  directly into the cited GoelRM Proposition 2.1 model construction.
- `GoelRMProp21Input`: Goel (Zenodo 25468064, Proposition 2.1(i)–(iii)), with
  compact `H`, continuous `label` and `λ_i`, cofinite retained primes, measurable draws
  `h_p p`, measurable `goodEvent p` with genuine almost-everywhere property
  `∀ᵐ ω ∂ν, ω ∈ goodEvent p`, exact cycle lengths, closed generation of `H` by the
  ACTUAL `lawSupportUnion ν retainedPrime h_p`, and conjugacy-class arithmetic Frobenius
  matching in `Γ_K`.
- `SchappacherCMInput`: Schappacher (LNM 1301, Ch. 0 §§3–4, Ch. I §§4.1.0–4.1.3),
  ray class finiteness, and GoelK Thm 3.1 / vL (24), scoped to retained places.
- `GoelRMBandsInput`: Goel (Zenodo 25468064, proof of Theorem 2.2 up to (2.3)) and
  Chen (Hexagon 2612.04936v1, (4.3)–(4.5), §4.2), on short pieces on `H` with concrete
  Lebesgue/Haar integrals `profileMass`, `profileMoment`, `profileCorr`, ambient
  real-affine coordinate description on `H` (from which pullback closure of full
  row-and-column `AffMonomial` is PROVED in Lean), and ordinary Borel measurability on
  `MonomialElem`.
- `GoelRMCor23Input`: Goel (Zenodo 25468064, Corollary 2.3 including (2.5)) applied to
  the genuine representation `U = (ρ^∨ ∘ label) ⊗ λ`, conditioned on `HasNoInvariants U`,
  with finite norm cutoffs (`finite_places_below`), actual `HasSum` Euler logarithmic
  derivative on `Re s > 1`, and weighted partial-sum bound `O(√x log²(2x))`.
- `AbelLaplaceBridgeInput`: General complex-analytic Laplace-transform bridge from the
  proof of Goel (Zenodo 25469082, Proposition 2.4), conditioned explicitly on the
  `finite_places_below`, `HasSum`, and `O(√x log²(2x))` prerequisites.
- `IrreducibleConstituentInput`: Tate (1979, §§1.4, 2.2–2.3, 3.1–3.5), Brauer induction,
  and Goel (Zenodo 25469082, proof of Lemma 3.2) for a single irreducible constituent,
  matching Proposition 2.1's arithmetic Frobenius label `frobArith` (`label (h_v v)`
  conjugate to `frobArith v`, so the dual trace evaluates `ρ` at geometric Frobenius
  `(frobArith v)⁻¹`), omitted local factors on `T^{I_v}` via `OmittedLocalFactors`,
  initial factorization on `Re s > 1` (continued to `Re s > 1/2` in Lean via meromorphic
  identity theorem), density + continuity uniqueness in `InvariantVanishingHypothesis`,
  and meromorphic Brauer quotient (order `≤ 1` PROVED unconditionally via Mathlib).
- `DedekindERHInput`: OpenAI (Dec 11, 2026, Theorem 1.1) + classical endpoint poles
  and boundary nonvanishing for `Λ_F(s, 1)`.
- `PureSemisimpleParameterInput`: Tate / Johansson semisimple primitive decomposition
  with per-constituent inducing groups `H_K : κ → Type`.
- `JohanssonAttachData`: Johansson (2015, Prop 7, Thm 9, Cor 10, Lemma 14) and
  Schappacher (Ch. 0 §5, pp. 6–7) indexed by an ACTUAL matrix representation `ρ`
  and cyclotomic/Tate character `tateChar : G_K →* ℂˣ`, binding the even-weight
  invariant multiplicity `weilParam.e` directly to `tateTwistedInvDim ρ tateChar (n / 2)`.
- `DiagonalActionData`: Links the fixed-locus Lefschetz trace of the actual diagonal
  group action `D = μ_m^r / μ_m` (`r ≥ 3`, `m ≥ 2`) on smooth diagonal hypersurface
  primitive cohomology through `diagonal_hypersurface_primitive_trace_count` to commuting
  rank-1 character idempotents.
- `FermatSepticOrbitData`: Ties the 6-dimensional Fermat septic `H^1` orbit (with
  6 pairwise distinct characters `charLines` permuted by `π_7 : G_K →* (ZMod 7)ˣ`) and
  Scholze Corollary 1.8 equivariant de Rham comparison on the selected `(ξ^1, ξ^1)` line
  vs the three regular differentials `ω_i = x^(i-1) y^(i-7) dx` (`i = 1, 2, 3`).
-/

/-! ## 1. Cited inputs for Proposition 2.1 (Common model for character lines) -/

/-- CM polarization and centralizer data for a single entry in an indexed family of CM
abelian varieties (Section 2, proof of Proposition 2.1). The polarization element `β`
is anti-invariant (`conj β = -β`, so the diagonal `tr(β x conj x)` vanishes identically),
and the pairing `tr(β x conj y)` satisfies genuine two-variable nondegeneracy. -/
structure CMMarkingData where
  B_ring : Type
  instCommRing : CommRing B_ring
  R_tr : Type
  instAddCommMonoid : AddCommMonoid R_tr
  G_gal : Type
  instFintype : Fintype G_gal
  conj : B_ring →+* B_ring
  hconj_invol : ∀ x, conj (conj x) = x
  tr : B_ring →+ R_tr
  β : B_ring
  /-- Anti-invariance of the CM polarization element `β` (`conj β = -β`). -/
  hβ_anti : conj β = -β
  /-- Two-variable nondegeneracy of the alternating trace form `tr(β x conj y)`
  (rules out `β = 0` on any nontrivial CM algebra while permitting `tr(β x conj x) = 0`). -/
  hβ_nondeg : ∀ x : B_ring, x ≠ 0 → ∃ y : B_ring, tr (β * x * conj y) ≠ 0
  act : G_gal → B_ring → B_ring
  hact_comm : ∀ (σ : G_gal) (e x : B_ring), conj e = e → act σ (e * x) = e * act σ x
  g : ℕ
  B_alg : Subalgebra ℝ (Fin g → Module.End ℝ ℂ)
  hB_le : B_alg ≤ complexPlaneCentralizer g
  hB_dim : Module.finrank ℝ B_alg = 2 * g

attribute [instance] CMMarkingData.instCommRing
attribute [instance] CMMarkingData.instAddCommMonoid
attribute [instance] CMMarkingData.instFintype

/-- The two algebraic prerequisites proved in Lean for each CM entry `C : CMMarkingData`
before invoking GoelRM Proposition 2.1's marked construction:
(1) self-adjointness of the Galois-averaged trace form for `E = B⁺`, and
(2) exact centralizer equality `B_alg = complexPlaneCentralizer g` (no simplicity needed). -/
def CMMarkingVerified (C : CMMarkingData) : Prop :=
  (∀ e x y : C.B_ring, C.conj e = e →
    (∑ σ : C.G_gal, C.tr (C.β * C.act σ (e * x) * C.conj (C.act σ y))) =
    (∑ σ : C.G_gal, C.tr (C.β * C.act σ x * C.conj (C.act σ (e * y))))) ∧
  C.B_alg = complexPlaneCentralizer C.g

/-- Cited input from Goel (Zenodo 25468064, Proposition 2.1(i)–(iii)):
compact group `H` surjecting onto finite Galois `Γ = Gal(L/ℚ)`, continuous unitary
characters `λ_i` on `H_K`, cofinite retained primes, probability space `(Ω, ν)` with
measurable random draws `h_p : Prime → Ω → H` and measurable full-measure events
`goodEvent p` (`∀ᵐ ω ∂ν, ω ∈ goodEvent p`), exact cycle lengths `IsExactCycleLen`,
norm match `q_v = p^f`, arithmetic Frobenius up to `Γ_K`-conjugacy (GoelRM pp. 3, 5),
simultaneous ordered-line eigenvalue match `λ_i(h_v) = ψ_i(v)`, and closed generation
of `H` by the ACTUAL union of retained law supports `lawSupportUnion ν retainedPrime h_p`. -/
structure GoelRMProp21Input
    (H Γ : Type*) [Group H] [TopologicalSpace H] [CompactSpace H] [MeasurableSpace H]
    [Group Γ] [Fintype Γ] [TopologicalSpace Γ]
    (Prime Place Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω)
    (ι : Type*) where
  prob_ν : IsProbabilityMeasure ν
  surj : GroupSurjection H Γ
  continuous_label : Continuous surj.label
  lam : ι → ContinuousUnitaryChar surj.H_K
  retainedPrime : Prime → Prop
  cofinite_retained : {p : Prime | ¬ retainedPrime p}.Finite
  primeNorm : Prime → ℕ
  primeNorm_ge_two : ∀ p, retainedPrime p → 2 ≤ primeNorm p
  placeNorm : Place → ℕ
  frobArith : Place → surj.Γ_K
  psi : ι → Place → ℂ
  h_p : Prime → Ω → H
  measurable_h_p : ∀ p, retainedPrime p → Measurable (h_p p)
  goodEvent : Prime → Set Ω
  goodEvent_meas : ∀ p, retainedPrime p → MeasurableSet (goodEvent p)
  /-- Genuine almost-everywhere full-measure event (`ν (goodEvent p)ᶜ = 0`). -/
  goodEvent_ae : ∀ p, retainedPrime p → ∀ᵐ ω ∂ν, ω ∈ goodEvent p
  /-- Support generation of `H` (GoelRM Prop 2.1(iii)): `H` is topologically generated
  by the ACTUAL union of measure supports of the retained draws `h_p`. -/
  supp_generates : closure (Subgroup.closure (lawSupportUnion ν retainedPrime h_p) : Set H) = Set.univ
  cyclePlace : Prime → Ω → CosetSpace surj.Γ_K → Place
  cycleLen : Prime → Ω → CosetSpace surj.Γ_K → ℕ
  cycleLen_exact : ∀ p ω t, retainedPrime p → ω ∈ goodEvent p →
    IsExactCycleLen (surj.label (h_p p ω)) t (cycleLen p ω t)
  norm_match : ∀ p ω t, retainedPrime p → ω ∈ goodEvent p →
    placeNorm (cyclePlace p ω t) = (primeNorm p) ^ (cycleLen p ω t)
  /-- Arithmetic Frobenius matches the return label UP TO `Γ_K`-CONJUGACY (GoelRM pp. 3, 5). -/
  label_conj_match : ∀ p ω (x : Γ) (xL : H), retainedPrime p → ω ∈ goodEvent p →
    surj.label xL = x →
    (hmem : returnElem (h_p p ω) (cycleLen p ω (x : CosetSpace surj.Γ_K)) xL ∈ surj.H_K) →
    ∃ c : surj.Γ_K,
      (⟨surj.label (returnElem (h_p p ω) (cycleLen p ω (x : CosetSpace surj.Γ_K)) xL), hmem⟩ : surj.Γ_K) =
        c⁻¹ * frobArith (cyclePlace p ω (x : CosetSpace surj.Γ_K)) * c
  eigenvalue_match : ∀ p ω (x : Γ) (xL : H) (i : ι), retainedPrime p → ω ∈ goodEvent p →
    surj.label xL = x →
    (hmem : returnElem (h_p p ω) (cycleLen p ω (x : CosetSpace surj.Γ_K)) xL ∈ surj.H_K) →
    (lam i).toFun ⟨returnElem (h_p p ω) (cycleLen p ω (x : CosetSpace surj.Γ_K)) xL, hmem⟩ =
      psi i (cyclePlace p ω (x : CosetSpace surj.Γ_K))

/-- Cited input from Schappacher (LNM 1301, Ch. 0 §§3–4 and Ch. I §§4.1.0–4.1.3) and
ray class finiteness, scoped to places arising at retained primes:
a finite list of unitarized algebraic Hecke characters `ψ_α` of `K` factors on retained
places as `ψ_α(v) = ε_α(frobArith(v)⁻¹) * ∏_i ψ_i(v)^(n_{α,i})` with finite-order
`ε_α : Γ_K →* ℂ` and integer exponents `n_{α,i} : ℤ`. -/
structure SchappacherCMInput
    {Γ : Type*} [Group Γ] (Γ_K : Subgroup Γ)
    (Place : Type*) (retainedPlace : Place → Prop) (ι α : Type*) [Fintype ι]
    (psiCM : ι → Place → ℂ) (psiHecke : α → Place → ℂ) where
  eps : α → UnitaryChar Γ_K
  exp : α → ι → ℤ
  frobArith : Place → Γ_K
  factorization : ∀ a v, retainedPlace v →
    psiHecke a v = (eps a).toFun (frobArith v)⁻¹ * ∏ i : ι, (psiCM i v) ^ (exp a i)

/-! ## 2. Cited inputs for Theorem 2.2 (Simultaneous inequalities / Condition C_*) -/

/-- Cited input from Goel (Zenodo 25468064, proof of Theorem 2.2 up to (2.3)) and
Chen (Hexagon 2612.04936v1, (4.3)–(4.5), §4.2), tied DIRECTLY to the compact group
model `M` with Haar probability `μ_H` on `H`, continuous measurable monomial projection
`π = monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar)`, ordinary Borel structure
`OpensMeasurableSpace` on `MonomialElem`, ambient real-affine coordinate description on `H`
(from which pullback closure of full row-and-column `AffMonomial` is DERIVED in Lean!),
and CONCRETE Lebesgue/Haar integrals `profileMass`, `profileMoment`, `profileCorr`. -/
structure GoelRMBandsInput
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
    (AffH : Set (H → ℝ)) where
  μ_H : Measure H
  prob_μ_H : IsProbabilityMeasure μ_H
  /-- Right invariance of Haar probability `μ_H` on `H`. -/
  haar_right_inv : ∀ h : H, μ_H.map (· * h) = μ_H
  /-- Continuity and measurability of `π = monomialProj` and right translations. -/
  continuous_proj : Continuous (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar))
  measurable_proj : Measurable (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar))
  measurable_mul_H : ∀ h : H, Measurable (fun x : H => x * h)
  measurable_mul_G : ∀ g : MonomialElem Γ M.surj.Γ_K ι,
    Measurable (fun x : MonomialElem Γ M.surj.Γ_K ι => x * g)
  /-- Ambient affine family `AffH` on `H` is closed under real affine combinations. -/
  affH_const : ∀ c : ℝ, (fun _ : H => c) ∈ AffH
  affH_add : ∀ f g : H → ℝ, f ∈ AffH → g ∈ AffH → (fun h => f h + g h) ∈ AffH
  affH_smul : ∀ (c : ℝ) (f : H → ℝ), f ∈ AffH → (fun h => c * f h) ∈ AffH
  /-- Ambient coordinate description of transported monomial entries on `H`:
  each `(r, t)` real/imaginary matrix coordinate of `π = monomialProj` and each
  regular-representation indicator of `Γ` lies in `AffH` (so Lean derives pullback
  closure of the entire row-and-column family `AffMonomial`). -/
  ambient_coord_re : ∀ (i : ι) (r t : CosetSpace M.surj.Γ_K),
    (fun h : H => if M.surj.label h • t = r then
      ((monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).phase i t).re else 0) ∈ AffH
  ambient_coord_im : ∀ (i : ι) (r t : CosetSpace M.surj.Γ_K),
    (fun h : H => if M.surj.label h • t = r then
      ((monomialProj M.surj L (fun j => (M.lam j).toUnitaryChar) h).phase i t).im else 0) ∈ AffH
  ambient_coord_reg : ∀ γ : Γ,
    (fun h : H => if M.surj.label h = γ then (1 : ℝ) else 0) ∈ AffH
  /-- Borel measurability of monomial matrix phase and label coordinates on `MonomialElem`. -/
  measurable_phase : ∀ (i : ι) (t : CosetSpace M.surj.Γ_K),
    Measurable (fun g : MonomialElem Γ M.surj.Γ_K ι => g.phase i t)
  measurable_label_eq : ∀ γ : Γ,
    MeasurableSet {g : MonomialElem Γ M.surj.Γ_K ι | g.label = γ}
  /-- Measurability of shift-expectation integrands on `MonomialElem`. -/
  measurable_eval_shift : ∀ (P : ℝ → MonomialElem Γ M.surj.Γ_K ι → ℝ),
    (∀ t, Measurable (P t)) →
    ∀ (p : Prime) (j : ℕ) (t : ℝ),
      Measurable (fun x : MonomialElem Γ M.surj.Γ_K ι =>
        ENNReal.ofReal (P t x) *
          ∫⁻ ω : Ω,
            ENNReal.ofReal (P (t + (j : ℝ) * Real.log (M.primeNorm p : ℝ))
              (x * (monomialProj M.surj L (fun i => (M.lam i).toUnitaryChar) (M.h_p p ω)) ^ j)) ∂ν)
  deltaMax : ℝ
  deltaMax_pos : 0 < deltaMax
  /-- Full-width nonnegative cost `C_{δ b}(b 1_{[S, S+δ)} f_H)` on `H` (GoelRM p. 6). -/
  costShort : ℝ → ℝ → ℝ → (H → ℝ) → ℝ≥0∞
  /-- Measurability in threshold `r` from ChenRM §4.2 and (4.5) on `H`. -/
  cost_measurable : ∀ S δ b l_H, 0 < δ → δ ≤ deltaMax → 0 < b → l_H ∈ AffH →
    Measurable (fun r : ℝ => costShort S δ b (fun h => clip (l_H h - r)))
  /-- Integrated affine-clip bound from ChenRM (4.3) on `H` (`0 < b`):
  `∫_{-B}^B C_{δ b} dr ≤ K * e^S * b²`. -/
  cost_affine_bound : ∀ l_H ∈ AffH, ∀ B : ℝ, 0 < B → ∀ δ : ℝ, 0 < δ → δ ≤ deltaMax →
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ S : ℝ, ∀ b : ℝ, 0 < b →
      ∫⁻ r in Set.Icc (-B) B, costShort S δ b (fun h => clip (l_H h - r)) ≤
        K * ENNReal.ofReal (Real.exp S * b ^ 2)
  /-- Constant shape bounds (`f_H = 0` and `f_H = 1`) on `H` (`0 < b`). -/
  cost_const_bound : ∀ δ : ℝ, 0 < δ → δ ≤ deltaMax →
    ∃ K₀ : ℝ≥0∞, K₀ ≠ ⊤ ∧ ∀ S : ℝ, ∀ b : ℝ, 0 < b →
      costShort S δ b (fun _ => 0) ≤ K₀ * ENNReal.ofReal (Real.exp S * b ^ 2) ∧
      costShort S δ b (fun _ => 1) ≤ K₀ * ENNReal.ofReal (Real.exp S * b ^ 2)
  /-- GoelRM (2.3) applied ON `H` to any finite collection of disjoint short pieces
  `J_α = [S_α, S_α + δ)` with positive heights `0 < b_α` and finite costs. -/
  correlation_short_bound : ∀ (n : ℕ)
    (S : Fin n → ℝ) (δ : ℝ) (b : Fin n → ℝ) (f_H : Fin n → H → ℝ),
    0 < δ → δ ≤ deltaMax →
    (∀ i, 0 < b i) →
    (∀ i, AdmittedShape AffH (f_H i)) →
    DisjointBands S δ →
    (∀ i, costShort (S i) δ (b i) (f_H i) ≠ ⊤) →
    let Q : ℝ → H → ℝ := fun t h =>
      ∑ i : Fin n, b i * (Set.Ico (S i) (S i + δ)).indicator (fun _ => f_H i h) t
    profileCorr μ_H ν M.retainedPrime M.primeNorm M.h_p Q ≤
      profileMass μ_H Q * profileMoment μ_H Q +
      ∑ i : Fin n, costShort (S i) δ (b i) (f_H i)

/-! ## 3. Cited inputs for Section 3 (Theorem 1.1: Artin–Hecke GRH & Holomorphy) -/

/-- The two cases of §3.3 (L460–473) establishing `U^{H_K} = 0` for the genuine
representation `U = (ρ^∨ ∘ label) ⊗ λ`:
- `finitePsi`: the finite-order Hecke character has already been absorbed into the finite
  Artin representation `ρ`, leaving residual character `λ = 1` (and `psi = 1` on retained
  places), with `label` surjective and `ρ^∨` having no invariants (`T^{Γ_K} = 0`).
- `infinitePsi`: `ρ` has finite image of exponent `N > 0`, `λ(h_v v) = ψ(v)` at retained
  places, and `ψ` extends to a continuous infinite-order character `psiGlobal` on a
  topological group `IdeleClassGrp` (`𝔸_K^× / K^×`) in which the subgroup generated by
  retained unramified uniformizers `unif '' {v | retainedPlace v}` is dense (weak
  approximation). Lean PROVES uniqueness directly from density and continuity! -/
inductive InvariantVanishingHypothesis
    {H_K Γ_K Place : Type*} [Group H_K] [Group Γ_K] {d : ℕ}
    (label : H_K →* Γ_K) (ρ : MatrixRep Γ_K d) (lam : H_K →* ℂ)
    (retainedPlace : Place → Prop) (h_v : Place → H_K) (psi : Place → ℂ) : Prop where
  | finitePsi (hlam : lam = 1) (hpsi_one : ∀ v, retainedPlace v → psi v = 1)
      (hsurj : Function.Surjective label) (hnoinv : HasNoInvariants ρ.dual)
  | infinitePsi (IdeleClassGrp : Type) [Group IdeleClassGrp] [TopologicalSpace IdeleClassGrp]
      (N : ℕ) (hN_pos : 0 < N)
      (hexp : ∀ g : Γ_K, ρ.toFun g ^ N = 1)
      (hmatch : ∀ v, retainedPlace v → lam (h_v v) = psi v)
      (psiGlobal : IdeleClassGrp →* ℂ)
      (hpsi_cont : Continuous psiGlobal)
      (unif : Place → IdeleClassGrp)
      (hunif_match : ∀ v, retainedPlace v → psiGlobal (unif v) = psi v)
      (hdense : closure (Subgroup.closure (unif '' {v : Place | retainedPlace v}) :
        Set IdeleClassGrp) = Set.univ)
      (hpsi_inf_order : ∀ k : ℕ, 0 < k → ∃ x : IdeleClassGrp, (psiGlobal x) ^ k ≠ 1)

/-- Cited input from Goel (Zenodo 25468064, Corollary 2.3 including (2.5)), conditioned
EXPLICITLY on `HasNoInvariants U` (proved in Lean from `InvariantVanishingHypothesis`),
with finite norm cutoffs (`finite_places_below`) and genuine `HasSum` Euler logarithmic
derivative on `Re s > 1` (eliminating divergent `tsum = 0` counterexamples!), plus
GoelRM Cor. 2.3's weighted partial-sum bound `O(√x log²(2x))` and (2.5) on `smoothedPrimeSum`. -/
structure GoelRMCor23Input
    {H_K : Type*} [Group H_K] {d : ℕ}
    (U : MatrixRep H_K d) (Place : Type*)
    (retainedPlace : Place → Prop) (h_v : Place → H_K)
    (B : ℂ → ℂ) where
  placeNorm : Place → ℕ
  placeNorm_ge_two : ∀ v, retainedPlace v → 2 ≤ placeNorm v
  /-- Local finiteness of prime powers below any threshold `X` (rules out repeated-place
  divergent series). -/
  finite_places_below : ∀ X : ℝ,
    {p : Place × ℕ+ | retainedPlace p.1 ∧
      ((p.2 : ℕ) : ℝ) * Real.log (placeNorm p.1 : ℝ) < X}.Finite
  traceCoeff : Place → ℕ → ℂ
  traceCoeff_eq : ∀ v j, retainedPlace v → traceCoeff v j = Matrix.trace (U.toFun (h_v v) ^ j)
  /-- Genuine `HasSum` (NOT divergent `tsum`!) for `-B'/B(s)` on `Re s > 1`. -/
  euler_log_deriv_hasSum : ∀ s : ℂ, 1 < s.re →
    HasSum
      (fun p : {p : Place × ℕ+ // retainedPlace p.1} =>
        ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) *
          traceCoeff p.1.1 (p.1.2 : ℕ) *
          ((placeNorm p.1.1 : ℂ) ^ (-((p.1.2 : ℕ) : ℂ) * s)))
      (-(deriv B s / B s))
  C_T : ℝ
  C_T_nonneg : 0 ≤ C_T
  /-- GoelRM Cor. 2.3: conditional on `U^{H_K} = 0`, `B` is a holomorphic unit on `Re s > 1/2`. -/
  B_holo : HasNoInvariants U → ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ B s
  B_ne_zero : HasNoInvariants U → ∀ s : ℂ, 1 / 2 < s.re → B s ≠ 0
  /-- GoelRM Cor. 2.3: weighted prime-power sum bound `≤ C_T √x log²(2x)` for `x ≥ 2`. -/
  weighted_sum_bound : HasNoInvariants U → ∀ x : ℝ, 2 ≤ x →
    ‖∑' p : {p : Place × ℕ+ // retainedPlace p.1 ∧
        ((placeNorm p.1 : ℝ) ^ (p.2 : ℕ)) ≤ x},
      ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) * traceCoeff p.1.1 (p.1.2 : ℕ)‖ ≤
      C_T * Real.sqrt x * (Real.log (2 * x)) ^ 2
  /-- GoelRM (2.5): conditional on `U^{H_K} = 0`, `Re P_α(X) ≤ C_T X log(2 + |α|)` for `X ≥ 1`. -/
  re_P_bound_ge_one : HasNoInvariants U → ∀ α : ℝ, ∀ X : ℝ, 1 ≤ X →
    (smoothedPrimeSum retainedPlace placeNorm traceCoeff α X).re ≤
      C_T * X * Real.log (2 + |α|)

/-- Separate general complex-analytic Abel-Laplace bridge (proof of GoelE Prop. 2.4,
distinct from GoelRM Cor. 2.3), EXPLICITLY CONDITIONED on the local finiteness,
`HasSum` Euler identity on `Re s > 1`, and `O(√x log²(2x))` weighted-sum prerequisites
supplied by `GoelRMCor23Input`!
(Analytic continuation from `Re z > 1/2` to `Re z > 0` is proved in Lean.) -/
structure AbelLaplaceBridgeInput
    {Place : Type*} (retainedPlace : Place → Prop) (placeNorm : Place → ℕ)
    (traceCoeff : Place → ℕ → ℂ) (B : ℂ → ℂ) (C_T : ℝ) where
  C_init : ℝ
  C_init_nonneg : 0 ≤ C_init
  re_P_bound_lt_one :
    (∀ X : ℝ, {p : Place × ℕ+ | retainedPlace p.1 ∧
      ((p.2 : ℕ) : ℝ) * Real.log (placeNorm p.1 : ℝ) < X}.Finite) →
    ∀ α : ℝ, ∀ X : ℝ, 0 ≤ X → X < 1 →
      (smoothedPrimeSum retainedPlace placeNorm traceCoeff α X).re ≤ C_init * X
  integrable_exp_P :
    (∀ x : ℝ, 2 ≤ x →
      ‖∑' p : {p : Place × ℕ+ // retainedPlace p.1 ∧
          ((placeNorm p.1 : ℝ) ^ (p.2 : ℕ)) ≤ x},
        ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) * traceCoeff p.1.1 (p.1.2 : ℕ)‖ ≤
        C_T * Real.sqrt x * (Real.log (2 * x)) ^ 2) →
    ∀ α : ℝ, ∀ z : ℝ, 0 < z →
      IntegrableOn
        (fun X : ℝ => Real.exp (-z * X) • smoothedPrimeSum retainedPlace placeNorm traceCoeff α X)
        (Set.Ioi 0) volume
  laplace_holo :
    (∀ x : ℝ, 2 ≤ x →
      ‖∑' p : {p : Place × ℕ+ // retainedPlace p.1 ∧
          ((placeNorm p.1 : ℝ) ^ (p.2 : ℕ)) ≤ x},
        ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) * traceCoeff p.1.1 (p.1.2 : ℕ)‖ ≤
        C_T * Real.sqrt x * (Real.log (2 * x)) ^ 2) →
    ∀ α : ℝ,
      DifferentiableOn ℂ
        (fun z : ℂ => z ^ 2 *
          ∫ X in Set.Ioi (0 : ℝ),
            Complex.exp (-z * (X : ℂ)) * smoothedPrimeSum retainedPlace placeNorm traceCoeff α X)
        {z : ℂ | 0 < z.re}
  abel_laplace_half_plane :
    (∀ s : ℂ, 1 < s.re →
      HasSum
        (fun p : {p : Place × ℕ+ // retainedPlace p.1} =>
          ((Real.log (placeNorm p.1.1 : ℝ) : ℝ) : ℂ) *
            traceCoeff p.1.1 (p.1.2 : ℕ) *
            ((placeNorm p.1.1 : ℂ) ^ (-((p.1.2 : ℕ) : ℂ) * s)))
        (-(deriv B s / B s))) →
    ∀ α : ℝ, ∀ z : ℂ, 1 / 2 < z.re →
      -(deriv B (1 / 2 + Complex.I * α + z) / B (1 / 2 + Complex.I * α + z)) =
        z ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
          Complex.exp (-z * (X : ℂ)) * smoothedPrimeSum retainedPlace placeNorm traceCoeff α X

/-- Cited input from Tate (1979, §§3.1–3.5), Brauer induction, and Goel (Zenodo 25469082,
proof of Lemma 3.2) for a single nontrivial irreducible constituent `T = ρ ⊗ ψ` (`T^{W_K} = 0`):
- Retained returns `h_v` match Proposition 2.1's arithmetic Frobenius label `frobArith`
  (`label (h_v v)` is `Γ_K`-conjugate to `frobArith v`) and `lam (h_v v) = psi v`; since
  `U = (ρ^∨ ∘ label) ⊗ λ`, Lean deduces
  `traceCoeff v j = psi(v)^j * Tr(ρ(frobArith(v)⁻¹)^j)` (geometric Frobenius = arithmetic⁻¹!).
- Omitted local factors on full tensor inertia invariants `T^{I_v}` and archimedean places
  are given explicitly by `OmittedLocalFactors` (their holomorphy and nonvanishing on
  `Re s > 0` are PROVED in Lean from `local_euler_and_gamma_units`).
- The Euler-product factorization `Λ = E_S * B` is assumed ONLY on the convergence
  half-plane `Re s > 1` (and CONTINUED to `Re s > 1/2` in Lean by meromorphic identity
  continuation).
- Meromorphic Brauer quotient `D_den s ≠ 0 → Lambda s = A_num s / D_den s` with entire
  `D_den`, `D_den 2 ≠ 0`, and split-theta `O((1 + r) log(2 + r))` bounds; `OrderAtMostOne`
  is PROVED unconditionally from Mathlib's Jensen and Poisson formulas. -/
structure IrreducibleConstituentInput
    (H_K Γ_K Place : Type*) [Group H_K] [Group Γ_K] (d : ℕ) where
  label : H_K →* Γ_K
  ρ : MatrixRep Γ_K d
  lam : UnitaryChar H_K
  ρ_dual : MatrixRep Γ_K d
  lam_dual : UnitaryChar H_K
  retainedPlace : Place → Prop
  h_v : Place → H_K
  /-- Arithmetic Frobenius element in `Γ_K` matching Proposition 2.1 (`frobGeom = frobArith⁻¹`). -/
  frobArith : Place → Γ_K
  psi : Place → ℂ
  psi_dual : Place → ℂ
  /-- Retained returns match Proposition 2.1's `label` and `frobArith` up to `Γ_K`-conjugacy. -/
  return_label_conj : ∀ v, retainedPlace v →
    ∃ c : Γ_K, label (h_v v) = c⁻¹ * frobArith v * c
  /-- Retained returns match Proposition 2.1's character evaluation `λ(h_v) = ψ(v)`. -/
  return_char_match : ∀ v, retainedPlace v → lam.toFun (h_v v) = psi v
  return_char_match_dual : ∀ v, retainedPlace v → lam_dual.toFun (h_v v) = psi_dual v
  inv_hyp : InvariantVanishingHypothesis label ρ lam.toFun retainedPlace h_v psi
  inv_hyp_dual : InvariantVanishingHypothesis label ρ_dual lam_dual.toFun retainedPlace h_v psi_dual
  Lambda : ℂ → ℂ
  Lambda_dual : ℂ → ℂ
  eps : ℂ → ℂ
  /-- Explicit finite product of omitted local Euler factors (unitary eigenvalues on
  the entire tensor inertia-invariant space `T^{I_v}`) and archimedean Gamma factors. -/
  omittedFactors : OmittedLocalFactors
  omittedFactors_dual : OmittedLocalFactors
  B : ℂ → ℂ
  B_dual : ℂ → ℂ
  /-- Meromorphy of `Lambda` and `Lambda_dual` at every complex point. -/
  meromorphic : ∀ s₀ : ℂ, ∃ m : ℤ, HasLaurentOrderAt Lambda s₀ m
  meromorphic_dual : ∀ s₀ : ℂ, ∃ m : ℤ, HasLaurentOrderAt Lambda_dual s₀ m
  /-- Initial Euler-product factorization `Λ = E_S * B` on `Re s > 1` ONLY
  (continued to `Re s > 1/2` in Lean via the meromorphic identity theorem!). -/
  factor_eq_gt_one : ∀ s : ℂ, 1 < s.re → Lambda s = omittedFactors.eval s * B s
  factor_eq_dual_gt_one : ∀ s : ℂ, 1 < s.re → Lambda_dual s = omittedFactors_dual.eval s * B_dual s
  /-- Functional equation `Λ(s) = ε(s) * Λ_dual(1 - s)` with entire nonvanishing `ε`. -/
  eps_entire : Entire eps
  eps_ne_zero : ∀ s : ℂ, eps s ≠ 0
  func_eq : ∀ s : ℂ, Lambda s = eps s * Lambda_dual (1 - s)
  /-- GoelRM Corollary 2.3 inputs on the ACTUAL genuine representations `U` and `U_dual`. -/
  cor23 : GoelRMCor23Input ((ρ.dual.comp label).twist lam.toFun) Place retainedPlace h_v B
  cor23_dual : GoelRMCor23Input ((ρ_dual.dual.comp label).twist lam_dual.toFun) Place retainedPlace h_v B_dual
  /-- Separate Abel-Laplace bridge conditioned on `cor23`'s prerequisites. -/
  abel_bridge : AbelLaplaceBridgeInput retainedPlace cor23.placeNorm cor23.traceCoeff B cor23.C_T
  /-- Meromorphic Brauer quotient `D_den s ≠ 0 → Lambda s = A_num s / D_den s` with
  entire `D_den`, `D_den 2 ≠ 0`, and split-theta `O((1 + r) log(2 + r))` growth bounds
  (GoelE proof of Lemma 3.2). Order `≤ 1` is deduced in Lean via Mathlib Jensen-Poisson. -/
  A_num : ℂ → ℂ
  D_den : ℂ → ℂ
  D_entire : Entire D_den
  D_at_two_ne_zero : D_den 2 ≠ 0
  quot_eq : ∀ s : ℂ, D_den s ≠ 0 → Lambda s = A_num s / D_den s
  C_theta : ℝ
  C_theta_nonneg : 0 ≤ C_theta
  A_growth : ∀ s : ℂ, Real.log (max 1 ‖A_num s‖) ≤
    C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖)
  D_growth : ∀ s : ℂ, Real.log (max 1 ‖D_den s‖) ≤
    C_theta * (1 + ‖s‖) * Real.log (2 + ‖s‖)

/-- Cited input for the completed Dedekind zeta function `Λ_F(s, 1)`:
classical analytic continuation with simple poles at `0` and `1` (Tate §3),
and OpenAI (Dec 11, 2026, Theorem 1.1, open strip `0 < Re s < 1`) + classical
boundary nonvanishing (`Re s ≥ 1, s ≠ 1` and reflection `Re s ≤ 0, s ≠ 0`). -/
structure DedekindERHInput (LambdaZeta : ℂ → ℂ) where
  endpoint_poles : OnlyEndpointPolesOfOrder LambdaZeta 1
  nonvanishing_off_line : NonvanishingOffCriticalLineAwayFromEndpoints LambdaZeta

/-- Cited decomposition of a pure semisimple algebraic parameter `r` of weight `w`
into `e = dim R^{W_F}` trivial summands and finitely many nontrivial irreducible
constituents `R_i`, each with its OWN inducing subgroup `H_K i`, finite Galois quotient
`Γ_K i`, and place set `Place i` (Tate (1.4.5)–(1.4.6), (2.2.3), (2.3.5);
Johansson Prop 7, Thm 9, Cor 10). -/
structure PureSemisimpleParameterInput (κ : Type*) [Fintype κ] where
  weight : ℤ
  e : ℕ
  H_K : κ → Type
  instGroupH : ∀ i : κ, Group (H_K i)
  Γ_K : κ → Type
  instGroupΓ : ∀ i : κ, Group (Γ_K i)
  Place : κ → Type
  dim_rep : κ → ℕ
  constituents : ∀ i : κ,
    @IrreducibleConstituentInput (H_K i) (Γ_K i) (Place i)
      (instGroupH i) (instGroupΓ i) (dim_rep i)
  LambdaZeta : ℂ → ℂ
  LambdaR : ℂ → ℂ
  /-- `Λ_F(s, R) = Λ_F(s, 1)^e * ∏_i Λ_F(s, R_i)`. -/
  product_eq : ∀ s : ℂ, LambdaR s = (LambdaZeta s) ^ e * ∏ i : κ, (constituents i).Lambda s

attribute [instance] PureSemisimpleParameterInput.instGroupH
attribute [instance] PureSemisimpleParameterInput.instGroupΓ

/-- The invariant-removed quotient `Λ_F(s, R) / Λ_F(s, 1)^e = ∏_i Λ_F(s, R_i)`. -/
noncomputable def PureSemisimpleParameterInput.normalizedQuotient
    {κ : Type*} [Fintype κ]
    (P : PureSemisimpleParameterInput κ) (s : ℂ) : ℂ :=
  ∏ i : κ, (P.constituents i).Lambda s

/-! ## 4. Cited inputs for Section 4 (Theorem 4.1 & §§4.1–4.2) -/

/-- Cited correspondence output from Johansson (2015, Prop 7, Thm 9, Cor 10, Lemma 14)
and Schappacher (Ch. 0 §5, pp. 6–7), INDEXED DIRECTLY BY the actual matrix representation
`ρ : G_K →* Matrix ι ι ℂ`, the cyclotomic/Tate character `tateChar : G_K →* ℂˣ`, the
completed Dedekind zeta function `LambdaZeta`, and cohomological weight `n`:
- For even `n`, `weilParam.e` is FORCED to equal `tateTwistedInvDim ρ tateChar (n / 2)`
  (computed directly from the actual `ℂ`-subspace of `G_K`-invariant vectors of
  `g ↦ (tateChar g)^(n/2) • ρ(g)`, with `(tateChar g)^0 = 1` automatically!).
- Lean DEDUCES `weilParam.weight = -n` from the good-place Frobenius modulus
  `q^(n/2) = q^(-w/2)`, and `weilParam.e = 0` for odd `n` from algebraicity `a + a = w`. -/
structure JohanssonAttachData
    {G_K ι : Type*} [Group G_K] [Fintype ι] [DecidableEq ι]
    (tateChar : G_K →* ℂˣ) (LambdaZeta : ℂ → ℂ)
    (ρ : G_K →* Matrix ι ι ℂ) (n : ℤ) (κ : Type*) [Fintype κ] where
  /-- The associated pure algebraic Weil parameter `r_ρ` of the representation `ρ`. -/
  weilParam : PureSemisimpleParameterInput κ
  /-- Matches the base field's completed Dedekind zeta function. -/
  zeta_eq : weilParam.LambdaZeta = LambdaZeta
  /-- Good-place Frobenius eigenvalue modulus comparison at a good prime `q > 1`:
  geometric Frobenius modulus `q^(n/2)` equals algebraic Weil modulus `q^(-w/2)`. -/
  goodPrimeNorm : ℝ
  goodPrimeNorm_gt_one : 1 < goodPrimeNorm
  modulus_match : goodPrimeNorm ^ ((n : ℝ) / 2) = goodPrimeNorm ^ (-(weilParam.weight : ℝ) / 2)
  /-- Completed L-function `Λ_K(s, r_ρ)` of the unnormalized parameter attached to `ρ`. -/
  Lambda_r : ℂ → ℂ
  /-- Unitary shift relation `Λ_K(s - w/2, r_ρ) = Λ_K(s, R)`. -/
  shift_by_weight : ∀ s : ℂ, Lambda_r (s - (weilParam.weight : ℂ) / 2) = weilParam.LambdaR s
  /-- Algebraicity of `ν_K^(-n/2)` whenever a trivial summand occurs (`e > 0`). -/
  trivial_requires_int_half : 0 < weilParam.e → ∃ a : ℤ, a + a = weilParam.weight
  /-- Preservation of trivial multiplicity for even `n`: `dim R^{W_K}` equals the ACTUAL
  fixed-subspace dimension `tateTwistedInvDim ρ tateChar (n / 2)` of `ρ(n/2)`. -/
  even_inv_match : Even n → weilParam.e = tateTwistedInvDim ρ tateChar (n / 2)

/-- Section 4.1 (`r ≥ 3`, `m ≥ 2`): Genuine commuting action of the finite diagonal group
`D = μ_m^r / μ_m` on the primitive middle cohomology `T_diag` of a smooth diagonal
hypersurface over a finite-index subgroup `H_diag ≤ G_K`, linking its fixed-locus
Lefschetz trace through `diagonal_hypersurface_primitive_trace_count` to commuting rank-1
orthogonal idempotents (`HasCommutingLineIdempotents T_diag`). -/
structure DiagonalActionData
    {G_K ι_diag : Type*} [Group G_K] [Fintype ι_diag] [DecidableEq ι_diag]
    (T_diag : G_K →* Matrix ι_diag ι_diag ℂ)
    (r m : ℕ) [NeZero m] (ζ : ℂ) where
  hr : 3 ≤ r
  hm : 2 ≤ m
  hζ : IsPrimitiveRoot ζ m
  /-- Finite-index subgroup `H_diag ≤ G_K` (corresponding to `K(μ_m)`) over which the
  diagonal group action commutes with the Galois action `T_diag`. -/
  H_diag : Subgroup G_K
  H_diag_fi : H_diag.FiniteIndex
  /-- Genuine action of the additive tuple group `(ℤ/mℤ)^r` factoring through
  `D = μ_m^r / μ_m` (identity acts as `1`, additive law, trivial on constant tuples)
  and commuting with `T_diag` over `H_diag`. -/
  actD : (Fin r → ZMod m) → Matrix ι_diag ι_diag ℂ
  actD_zero : actD 0 = 1
  actD_add : ∀ d₁ d₂ : Fin r → ZMod m, actD (d₁ + d₂) = actD d₁ * actD d₂
  actD_const : ∀ lam : ZMod m, actD (fun _ => lam) = 1
  actD_comm : ∀ (h : H_diag) (d : Fin r → ZMod m),
    actD d * T_diag h.1 = T_diag h.1 * actD d
  /-- Lefschetz fixed-locus trace formula on primitive cohomology (`(-1)^(r-2)` times
  the fixed-locus Euler characteristic sum minus ambient contribution `r - 1`). -/
  lefschetz_fixed_locus : ∀ d : Fin r → ZMod m,
    Matrix.trace (actD d) =
      ((-1 : ℂ) ^ (r - 2)) *
        (∑ lam : ZMod m, (diagBlockEulerQ m (blockCount d lam) : ℂ) - ((r : ℂ) - 1))
  /-- Standard finite abelian character theory for the commuting `D`-action `actD`:
  once Lean proves `∀ d, Tr(actD d) = diagPrimitiveCharSum ζ d` via
  `diagonal_hypersurface_primitive_trace_count`, each primitive character occurs with
  multiplicity `1`, producing commuting rank-1 orthogonal idempotents over `H_diag`. -/
  charDecomp_from_trace :
    (∀ d : Fin r → ZMod m, Matrix.trace (actD d) = diagPrimitiveCharSum ζ d) →
    HasCommutingLineIdempotents T_diag

/-- Concrete Fermat septic `H^1` 6-character orbit over `G_K` (§4.2):
- Ties the 6-dimensional Galois representation `T_septic` indexed by `(ZMod 7)ˣ` to the
  cyclotomic surjection `π_7 : G_K →* (ZMod 7)ˣ`, requiring 6 PAIRWISE DISTINCT characters
  (`charLines_injective`, excluding trivial-character models) permuted by `π_7`.
- Uses ONLY the standard 15-element plane-curve regular differential basis
  `{x^a y^(b - 6) dx | a, b : ℕ, a + b ≤ 4}` of a smooth degree-7 curve together with
  equivariant de Rham comparison (Scholze, Corollary 1.8) against BOTH separate scaling
  actions on `(x, y)`. Lean DERIVES that only the three diagonal pairs `a = b ≤ 2`
  (`ω_i = x^(i-1) y^(i-7) dx`, `i = 1, 2, 3`) can hit `(ξ^1, ξ^1)` and proves
  `hodgeJump g = septicJump (π_7 g)` without assuming the paper's reduction! -/
structure FermatSepticOrbitData (G_K : Type*) [Group G_K] where
  π_7 : G_K →* (ZMod 7)ˣ
  π_7_surj : Function.Surjective π_7
  /-- Fixed primitive 7th root of unity `ξ` in the coefficient field. -/
  ξ : ℂ
  hξ : IsPrimitiveRoot ξ 7
  /-- 6-dimensional `H^1` orbit representation indexed by the 6 character labels `(ZMod 7)ˣ`. -/
  T_septic : G_K →* Matrix (ZMod 7)ˣ (ZMod 7)ˣ ℂ
  /-- Over `ker π_7` (`ℚ(ζ_7)`), `T_septic` splits into 6 PAIRWISE DISTINCT character lines. -/
  P_basis : (Matrix (ZMod 7)ˣ (ZMod 7)ˣ ℂ)ˣ
  charLines : (ZMod 7)ˣ → π_7.ker →* ℂ
  charLines_injective : Function.Injective charLines
  splits_over_cyclotomic : ∀ h : π_7.ker,
    (P_basis : Matrix (ZMod 7)ˣ (ZMod 7)ˣ ℂ) * T_septic h.1 * P_basis.inv =
      Matrix.diagonal (fun a => charLines a h)
  /-- Galois action permutes the 6 distinct character labels via `π_7`, identifying the orbit. -/
  orbit_perm : ∀ (g h : G_K) (hh : h ∈ π_7.ker) (hh' : g⁻¹ * h * g ∈ π_7.ker) (a : (ZMod 7)ˣ),
    charLines a ⟨g⁻¹ * h * g, hh'⟩ = charLines (π_7 g * a) ⟨h, hh⟩
  /-- De Rham / Hodge-Tate filtration jump of the selected `(ξ^1, ξ^1)` line at `g`. -/
  hodgeJump : G_K → ℤ
  /-- Equivariant de Rham comparison (Scholze, Corollary 1.8) against the FULL 15-element
  regular differential basis `x^a y^(b - 6) dx` (`a, b : ℕ`, `a + b ≤ 4`) of the smooth
  degree-7 plane curve `x^7 + y^7 = 1`: the selected `(ξ^1, ξ^1)` line has filtration
  jump `1` at `g` (embedding `j(ζ_7) = ξ^(π_7 g)`) iff some basis differential
  `x^a y^(b - 6) dx` (`a + b ≤ 4`, `x`-scaling exponent `a + 1`, `y`-scaling exponent
  `b - 6`) carries both scaling eigenvalues `(ξ^1, ξ^1)` under `j`. -/
  scholze_comparison : ∀ g : G_K,
    (hodgeJump g = 0 ∨ hodgeJump g = 1) ∧
    (hodgeJump g = 1 ↔
      ∃ a b : ℕ, a + b ≤ 4 ∧
        ξ ^ (((π_7 g : ZMod 7) * ((a + 1 : ℕ) : ZMod 7)).val) = ξ ^ (1 : ℕ) ∧
        ξ ^ (((π_7 g : ZMod 7) * (((b : ℤ) - 6 : ℤ) : ZMod 7)).val) = ξ ^ (1 : ℕ))

end GrhAlgebraicWeil
