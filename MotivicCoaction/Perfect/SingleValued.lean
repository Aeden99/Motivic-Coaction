/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Perfect.Basic
public import MotivicCoaction.Examples.Kummer
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The single-valued period map

Let `σ` be an endomorphism of the `R`-algebra `K`, that is, a ring endomorphism of `K` that fixes
the image of `R`. The example to keep in mind is complex conjugation on `K = ℂ`, with `R = ℚ`.
For a perfect realization with period matrix `P` (rows: cycles, columns: forms) and inverse
matrix `Q`, the *single-valued period matrix* is

`P^sv = σ(P)⁻¹ P = σ(Q) P`.

It is a square matrix on the de Rham side. Without bases, it is the pairing between the dual of
the de Rham module and the de Rham module given by

`sv (η, ω) = ∑ i, σ (Q (η, bᵢ)) * P (bᵢ*, ω)`

for any basis `(bᵢ)` of the Betti module: the composite of the `σ`-conjugate of the inverse period
pairing with the period pairing. For `K = ℂ` and complex conjugation this is the single-valued
period matrix of Brown and Dupont.

In the language of this repository, conjugating the values of a comparison by `σ` gives a
comparison again (`Comparison.conj`), and the single-valued pairings are the composite

`svComparison σ = (invComparison.conj σ).comp comparison`

of the conjugate of the inverse comparison of `MotivicCoaction.Perfect.Basic` with the period
comparison. This is a comparison of the de Rham fibre with itself, so compatibility with
morphisms of perfect realizations needs no proof, and its period map

`sv σ : 𝒫^𝔡𝔯 → K`,   `[X, η, ω]^𝔡𝔯 ↦ sv (η, ω)`

is the single-valued period map on the formal de Rham periods of perfect realizations. The
identities that hold for formal reasons are proved for comparisons and then read off on period
maps:

* `sv` is the counit when `σ` is the identity;
* `σ(P) P^sv = P`: the period map is the convolution of its conjugate with `sv`;
* `P^sv Q = σ(Q)`;
* `P^sv` for a composite `τ ∘ σ` is `τ(P^sv_σ) P^sv_τ`, so that `σ(P^sv) P^sv = 1` when `σ` is an
  involution.

No real Frobenius and no Hodge structure appear here. The conjugation acts on the ring of values
only, and `σ` is arbitrary.

## The logarithm

For the Kummer matrix `P = !![1, ℓ; 0, t]` with `t` invertible,

`P^sv = !![1, ℓ - σ ℓ * (σ t⁻¹ * t); 0, σ t⁻¹ * t]`,

and if `σ t = -t` this is `!![1, ℓ + σ ℓ; 0, -1]`. So `sv (𝕃^𝔡𝔯) = -1` and
`sv (log^𝔡𝔯) = ℓ + σ ℓ`. For `K = ℂ`, complex conjugation, `ℓ = log x` and `t = 2πi` the last
number is `log |x|²`, the single-valued version of the logarithm
(`PerfectKummer.sv_logdr_complex`).

## Main definitions

* `MotivicCoaction.Comparison.conj`: the conjugate of a comparison by a homomorphism of
  algebras.
* `MotivicCoaction.PerfectRealization.svComparison`: the single-valued comparison of the de Rham
  fibre with itself.
* `MotivicCoaction.PerfectRealization.sv`: the single-valued period map.
* `MotivicCoaction.PerfectKummer.unit`, `MotivicCoaction.PerfectKummer.lefschetz`,
  `MotivicCoaction.PerfectKummer.kummer`: the perfect versions of the three realizations of
  `MotivicCoaction.Examples.Kummer`, with the two morphisms `ofUnit` and `toLefschetz` and the
  formal de Rham periods `onedr`, `lefdr` and `logdr`.

## Main statements

* `MotivicCoaction.Comparison.conj_comp`: conjugation is compatible with composition.
* `MotivicCoaction.PerfectRealization.svComparison_pairing`,
  `MotivicCoaction.PerfectRealization.sv_pdr`: the formula for `sv` in an arbitrary basis of the
  Betti module.
* `MotivicCoaction.PerfectRealization.sv_eq`: `sv` is the convolution of the conjugate of the
  inverse period map with the period map.
* `MotivicCoaction.PerfectRealization.svComparison_id`: `sv` is the counit for `σ = id`.
* `MotivicCoaction.PerfectRealization.conj_comparison_comp_svComparison`,
  `MotivicCoaction.PerfectRealization.per_eq_mul_conj_per_sv`: `σ(P) P^sv = P`.
* `MotivicCoaction.PerfectRealization.svComparison_comp`,
  `MotivicCoaction.PerfectRealization.conj_svComparison_comp_svComparison`: the cocycle identity
  and `σ(P^sv) P^sv = 1` for an involution.
* `MotivicCoaction.PerfectRealization.sv_pdr_ofMatrix`: for a matrix realization, `sv` gives the
  entries of `σ(Q) P`.
* `MotivicCoaction.PerfectKummer.sv_lefdr`, `MotivicCoaction.PerfectKummer.sv_logdr`:
  `sv (𝕃^𝔡𝔯) = -1` and `sv (log^𝔡𝔯) = ℓ + σ ℓ`.
* `MotivicCoaction.PerfectKummer.sv_logdr_complex`: over the complex numbers,
  `sv (log^𝔡𝔯) = log |x|²`.

## Implementation notes

The endomorphism is taken as a homomorphism of algebras `σ : K →ₐ[R] K`. This is the same datum
as a ring homomorphism `σ : K →+* K` with `σ (algebraMap R K r) = algebraMap R K r` for all `r`,
from which it is obtained as `{ σ with commutes' := h }`. When `R = ℚ` the condition holds for
every ring homomorphism.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

universe u v w w'

namespace Comparison

/-! ### Conjugation of comparisons -/

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C] {F G H : Fibre R C}

section Conj

variable {K K' K'' : Type*} [Ring K] [Algebra R K] [Ring K'] [Algebra R K'] [Ring K'']
  [Algebra R K'']

/-- The conjugate of a comparison by a homomorphism of `R`-algebras `σ : K → K'`: the comparison
with pairings `(γ, v) ↦ σ ⟨γ, v⟩`. For `K = K' = ℂ` and complex conjugation, it replaces every
period by its complex conjugate. The pairings stay `R`-bilinear because `σ` fixes the image of
`R`. -/
def conj (c : Comparison F G K) (σ : K →ₐ[R] K') : Comparison F G K' where
  pairing X := (c.pairing X).compr₂ σ.toLinearMap
  pairing_comp f γ v := by
    rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply, c.pairing_comp f γ v]

@[simp]
theorem conj_pairing (c : Comparison F G K) (σ : K →ₐ[R] K') (X : C) (γ : Dual R (F.obj X))
    (v : G.obj X) : (c.conj σ).pairing X γ v = σ (c.pairing X γ v) :=
  rfl

/-- The period map of a conjugate comparison is the conjugate of the period map. -/
theorem per_conj (c : Comparison F G K) (σ : K →ₐ[R] K') :
    (c.conj σ).per = σ.toLinearMap ∘ₗ c.per :=
  MatrixCoeff.hom_ext fun X γ v => by simp

@[simp]
theorem per_conj_apply (c : Comparison F G K) (σ : K →ₐ[R] K') (x : MatrixCoeff F G) :
    (c.conj σ).per x = σ (c.per x) :=
  LinearMap.congr_fun (per_conj c σ) x

/-- Conjugating by the identity does nothing. -/
@[simp]
theorem conj_id (c : Comparison F G K) : c.conj (AlgHom.id R K) = c := by
  ext X γ v
  simp

/-- Conjugating twice is conjugating by the composite. -/
theorem conj_conj (c : Comparison F G K) (σ : K →ₐ[R] K') (τ : K' →ₐ[R] K'') :
    (c.conj σ).conj τ = c.conj (τ.comp σ) := by
  ext X γ v
  simp

end Conj

section ConjComp

variable {K K' : Type*} [CommRing K] [Algebra R K] [CommRing K'] [Algebra R K']

/-- The conjugate of the evaluation comparison is the evaluation comparison, because the
conjugation fixes the image of `R`. -/
@[simp]
theorem conj_refl (σ : K →ₐ[R] K') : (refl F K).conj σ = refl F K' := by
  ext X γ v
  simp

/-- **Conjugation is compatible with composition of comparisons**: the conjugate of a product of
period matrices is the product of the conjugates. -/
theorem conj_comp (c : Comparison F G K) (d : Comparison G H K) (σ : K →ₐ[R] K') :
    (c.comp d).conj σ = (c.conj σ).comp (d.conj σ) := by
  ext X γ v
  rw [conj_pairing, comp_pairing c d (Free.chooseBasis R (G.obj X)),
    comp_pairing (c.conj σ) (d.conj σ) (Free.chooseBasis R (G.obj X)), map_sum]
  simp only [map_mul, conj_pairing]

end ConjComp

end Comparison

namespace PerfectRealization

open Realization (Hom)

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section SingleValued

/-! ### The single-valued comparison and its period map -/

variable (σ τ : K →ₐ[R] K)

/-- **The single-valued comparison** attached to an endomorphism `σ` of the `R`-algebra `K`: the
comparison of the de Rham fibre with itself obtained by composing the `σ`-conjugate of the
inverse comparison with the period comparison. In matrices, `P^sv = σ(P)⁻¹ P`. -/
noncomputable def svComparison : Comparison (deRhamFibre.{u, v, w} R K) (deRhamFibre R K) K :=
  ((invComparison R K).conj σ).comp (comparison R K)

/-- **The single-valued pairing in an arbitrary finite basis** `(bᵢ)` of the Betti module:
`sv (η, ω) = ∑ i, σ (Q (η, bᵢ)) * P (bᵢ*, ω)`. -/
theorem svComparison_pairing (X : PerfectRealization.{u, v, w} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.B) (η : Dual R X.dR) (ω : X.dR) :
    (svComparison σ).pairing X η ω = ∑ i, σ (X.invPeriod η (b i)) * X.period (b.coord i) ω :=
  Comparison.comp_pairing ((invComparison R K).conj σ) (comparison R K) b η ω

/-- The single-valued pairing of a perfect realization is the composite of the conjugate of its
inverse period pairing with its period pairing. -/
theorem svComparison_pairing_eq_comp (X : PerfectRealization.{u, v, w} R K) :
    (svComparison σ).pairing X =
      Pairing.comp (X.invPeriod.compr₂ σ.toLinearMap) X.period :=
  Comparison.comp_pairing_eq_comp ((invComparison R K).conj σ) (comparison R K) X

/-- **The single-valued period map** `sv : 𝒫^𝔡𝔯 → K` on the formal de Rham periods of perfect
realizations, attached to an endomorphism `σ` of the `R`-algebra `K`. It is the period map of the
single-valued comparison, and sends `[X, η, ω]^𝔡𝔯` to `∑ i, σ (Q (η, bᵢ)) * P (bᵢ*, ω)`. -/
noncomputable def sv : DeRhamPeriods.{u, v, w} R K →ₗ[R] K :=
  (svComparison σ).per

/-- **The single-valued period of a generator**, in an arbitrary finite basis `(bᵢ)` of the Betti
module: `sv [X, η, ω]^𝔡𝔯 = ∑ i, σ (Q (η, bᵢ)) * P (bᵢ*, ω)`. -/
theorem sv_pdr (X : PerfectRealization.{u, v, w} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.B) (η : Dual R X.dR) (ω : X.dR) :
    sv σ (pdr X η ω) = ∑ i, σ (X.invPeriod η (b i)) * X.period (b.coord i) ω := by
  rw [sv, pdr, Comparison.per_mk (svComparison σ) X η ω, svComparison_pairing σ X b]

/-- **The single-valued period map is the convolution of the conjugate of the inverse period map
with the period map**: split a formal de Rham period through the Betti fibre, apply `σ` to the
inverse period of the left factor, and multiply by the period of the right factor. -/
theorem sv_eq :
    sv.{u, v, w} σ =
      LinearMap.mul' R K ∘ₗ TensorProduct.map (σ.toLinearMap ∘ₗ invPer R K) (per R K) ∘ₗ
        MatrixCoeff.comul (deRhamFibre R K) (bettiFibre R K) (deRhamFibre R K) := by
  rw [sv, svComparison, Comparison.per_comp, Comparison.per_conj]
  rfl

/-- **For the identity of `K` the single-valued comparison is the evaluation comparison**: the
single-valued period matrix is `P⁻¹ P = 1`. -/
@[simp]
theorem svComparison_id :
    svComparison.{u, v, w} (AlgHom.id R K) = Comparison.refl (deRhamFibre R K) K := by
  rw [svComparison, Comparison.conj_id, invComparison_comp_comparison]

/-- For the identity of `K` the single-valued period map is the counit. -/
theorem sv_id :
    sv.{u, v, w} (AlgHom.id R K) =
      Algebra.linearMap R K ∘ₗ MatrixCoeff.counit (deRhamFibre R K) := by
  rw [sv, svComparison_id, Comparison.per_refl]

/-- For the identity of `K` the single-valued period of `[X, η, ω]^𝔡𝔯` is `η ω`. -/
theorem sv_id_pdr (X : PerfectRealization.{u, v, w} R K) (η : Dual R X.dR) (ω : X.dR) :
    sv (AlgHom.id R K) (pdr X η ω) = algebraMap R K (η ω) := by
  rw [sv_id, LinearMap.comp_apply, pdr, MatrixCoeff.counit_mk]
  rfl

/-- **The period comparison is its conjugate twisted by the single-valued comparison**:
`σ(P) P^sv = P`. This characterizes the single-valued comparison, since the conjugate of the
period comparison is invertible. -/
theorem conj_comparison_comp_svComparison :
    ((comparison.{u, v, w} R K).conj σ).comp (svComparison σ) = comparison R K := by
  rw [svComparison, ← Comparison.comp_assoc, ← Comparison.conj_comp,
    comparison_comp_invComparison, Comparison.conj_refl, Comparison.refl_comp]

/-- The identity `σ(P) P^sv = P` in an arbitrary finite basis `(dⱼ)` of the de Rham module:
`∑ j, σ (P (γ, dⱼ)) * sv (dⱼ*, ω) = P (γ, ω)`. -/
theorem sum_conj_period_mul_sv (X : PerfectRealization.{u, v, w} R K) {κ : Type*} [Fintype κ]
    (d : Basis κ R X.dR) (γ : Dual R X.B) (ω : X.dR) :
    ∑ j, σ (X.period γ (d j)) * (svComparison σ).pairing X (d.coord j) ω = X.period γ ω := by
  have h := Comparison.comp_pairing ((comparison R K).conj σ) (svComparison σ) d γ ω
  rw [conj_comparison_comp_svComparison] at h
  exact h.symm

/-- **The period map is the convolution of its conjugate with the single-valued period map**:
for a formal period `x` with coaction `Δ x = ∑ x' ⊗ x''`, one has
`per x = ∑ σ (per x') * sv x''`. -/
theorem per_eq_mul_conj_per_sv (x : Periods.{u, v, w} R K) :
    per R K x =
      LinearMap.mul' R K
        (TensorProduct.map (σ.toLinearMap ∘ₗ per R K) (sv σ) (coaction R K x)) := by
  have h := Comparison.per_comp ((comparison.{u, v, w} R K).conj σ) (svComparison σ)
  rw [conj_comparison_comp_svComparison, Comparison.per_conj] at h
  exact LinearMap.congr_fun h x

/-- The single-valued comparison followed by the inverse comparison is the conjugate of the
inverse comparison: `P^sv Q = σ(Q)`. -/
theorem svComparison_comp_invComparison :
    (svComparison.{u, v, w} σ).comp (invComparison R K) = (invComparison R K).conj σ := by
  rw [svComparison, Comparison.comp_assoc, comparison_comp_invComparison, Comparison.comp_refl]

/-- **The cocycle identity** for single-valued comparisons: the single-valued comparison of a
composite `τ ∘ σ` is the `τ`-conjugate of the one of `σ`, composed with the one of `τ`. In
matrices, `(τσ)(Q) P = τ(σ(Q) P) τ(Q) P`. -/
theorem svComparison_comp :
    svComparison.{u, v, w} (τ.comp σ) = ((svComparison σ).conj τ).comp (svComparison τ) := by
  rw [svComparison, svComparison, svComparison, Comparison.conj_comp, Comparison.conj_conj,
    Comparison.comp_assoc, ← Comparison.comp_assoc ((comparison R K).conj τ),
    ← Comparison.conj_comp, comparison_comp_invComparison, Comparison.conj_refl,
    Comparison.refl_comp]

/-- **For an involution `σ`, the conjugate of the single-valued comparison is its inverse**:
`σ(P^sv) P^sv = 1`. For complex conjugation this says that the complex conjugate of the
single-valued period matrix is its inverse. -/
theorem conj_svComparison_comp_svComparison (hσ : σ.comp σ = AlgHom.id R K) :
    ((svComparison.{u, v, w} σ).conj σ).comp (svComparison σ) =
      Comparison.refl (deRhamFibre R K) K := by
  rw [← svComparison_comp, hσ, svComparison_id]

/-- For an involution `σ`, the convolution of the conjugate of the single-valued period map with
the single-valued period map is the counit: for a formal de Rham period `x` with
`Δ x = ∑ x' ⊗ x''`, one has `∑ σ (sv x') * sv x'' = ε x`. -/
theorem mul_conj_sv_sv_comul (hσ : σ.comp σ = AlgHom.id R K) (x : DeRhamPeriods.{u, v, w} R K) :
    LinearMap.mul' R K
        (TensorProduct.map (σ.toLinearMap ∘ₗ sv σ) (sv σ) (Coalgebra.comul (R := R) x)) =
      algebraMap R K (Coalgebra.counit (R := R) x) := by
  have h := Comparison.per_comp ((svComparison.{u, v, w} σ).conj σ) (svComparison σ)
  rw [conj_svComparison_comp_svComparison σ hσ, Comparison.per_refl, Comparison.per_conj] at h
  exact (LinearMap.congr_fun h x).symm

end SingleValued

section Matrix

/-! ### Matrix realizations -/

variable {m n : Type w'} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The single-valued periods of a perfect matrix realization are the entries of `σ(Q) P`**,
where `P` is the period matrix and `Q` its inverse:
`sv [ωⱼ*, ωⱼ']^𝔡𝔯 = ∑ i, σ (Q j i) * P i j'`. -/
theorem sv_pdr_ofMatrix (σ : K →ₐ[R] K) (P : m → n → K) (Q : n → m → K)
    (hPQ : ∀ i i', ∑ j, P i j * Q j i' = if i = i' then 1 else 0)
    (hQP : ∀ j j', ∑ i, Q j i * P i j' = if j = j' then 1 else 0) (j j' : n) :
    sv σ (pdr (ofMatrix R P Q hPQ hQP) (LinearMap.proj j) (Pi.single j' 1)) =
      ∑ i, σ (Q j i) * P i j' := by
  rw [sv_pdr σ (ofMatrix R P Q hPQ hQP) (Pi.basisFun R m)]
  simp [Realization.basisFun_coord]

end Matrix

end PerfectRealization

namespace PerfectKummer

/-! ### The Kummer realization

The three realizations of `MotivicCoaction.Examples.Kummer` are perfect as soon as the period `t`
of the Lefschetz realization is invertible. The inverse of the Kummer matrix `!![1, ℓ; 0, t]` is
`!![1, -(ℓ * t⁻¹); 0, t⁻¹]`. The underlying realizations are those of the earlier file, by
definition, so the two morphisms of the Kummer extension are available without change. -/

open PerfectRealization

open Realization (Hom)

variable (R : Type u) (K : Type v) [CommRing R] [CommRing K] [Algebra R K]

/-- The perfect unit realization `ℚ(0)`: rank one on both sides, with period `1`. -/
noncomputable abbrev unit : PerfectRealization.{u, v, u} R K :=
  ofMatrix R ![![(1 : K)]] ![![(1 : K)]] (fun i i' => by simp [Subsingleton.elim i i'])
    (fun j j' => by simp [Subsingleton.elim j j'])

variable {K}

/-- The perfect Lefschetz realization `ℚ(-1)`: rank one on both sides, with period a unit `t`
of `K` and inverse period `t⁻¹`. For `t = 2πi` this is `H¹(𝔾ₘ)`. -/
noncomputable abbrev lefschetz (t : Kˣ) : PerfectRealization.{u, v, u} R K :=
  ofMatrix R ![![(t : K)]] ![![((t⁻¹ : Kˣ) : K)]] (fun i i' => by simp [Subsingleton.elim i i'])
    (fun j j' => by simp [Subsingleton.elim j j'])

/-- The perfect Kummer realization, with period matrix `!![1, ℓ; 0, t]` for a unit `t` of `K` and
inverse matrix `!![1, -(ℓ * t⁻¹); 0, t⁻¹]`. For `ℓ = log x` and `t = 2πi` this is
`H¹(𝔾ₘ, {1, x})`. -/
noncomputable abbrev kummer (ℓ : K) (t : Kˣ) : PerfectRealization.{u, v, u} R K :=
  ofMatrix R ![![1, ℓ], ![0, (t : K)]] ![![1, -(ℓ * ((t⁻¹ : Kˣ) : K))], ![0, ((t⁻¹ : Kˣ) : K)]]
    (fun i i' => by fin_cases i <;> fin_cases i' <;> simp [Fin.sum_univ_two])
    (fun j j' => by fin_cases j <;> fin_cases j' <;> simp [Fin.sum_univ_two, mul_assoc])

variable (K) in
/-- The realization underlying the perfect unit realization is the unit realization. -/
theorem unit_toRealization : (unit R K).toRealization = Kummer.unit R K :=
  rfl

/-- The realization underlying the perfect Lefschetz realization is the Lefschetz
realization. -/
theorem lefschetz_toRealization (t : Kˣ) :
    (lefschetz R t).toRealization = Kummer.lefschetz R (t : K) :=
  rfl

/-- The realization underlying the perfect Kummer realization is the Kummer realization. -/
theorem kummer_toRealization (ℓ : K) (t : Kˣ) :
    (kummer R ℓ t).toRealization = Kummer.kummer R ℓ (t : K) :=
  rfl

/-- The inclusion `ℚ(0) → K_x` of the unit into the Kummer realization, as a morphism of perfect
realizations. -/
noncomputable def ofUnit (ℓ : K) (t : Kˣ) : unit R K ⟶ kummer R ℓ t :=
  Kummer.ofUnit R ℓ (t : K)

/-- The projection `K_x → ℚ(-1)` of the Kummer realization onto the Lefschetz realization, as a
morphism of perfect realizations. -/
noncomputable def toLefschetz (ℓ : K) (t : Kˣ) : kummer R ℓ t ⟶ lefschetz R t :=
  Kummer.toLefschetz R ℓ (t : K)

variable (K) in
/-- The formal de Rham period `1^𝔡𝔯 = [ℚ(0), ω*, ω]^𝔡𝔯` of perfect realizations. -/
noncomputable def onedr : DeRhamPeriods.{u, v, u} R K :=
  pdr (unit R K) (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal de Rham Lefschetz period `𝕃^𝔡𝔯 = [ℚ(-1), ω*, ω]^𝔡𝔯` of perfect realizations. -/
noncomputable def lefdr (t : Kˣ) : DeRhamPeriods.{u, v, u} R K :=
  pdr (lefschetz R t) (LinearMap.proj 0) (Pi.single 0 1)

/-- The formal de Rham logarithm `log^𝔡𝔯 = [K_x, ω₀*, ω₁]^𝔡𝔯` of perfect realizations. -/
noncomputable def logdr (ℓ : K) (t : Kˣ) : DeRhamPeriods.{u, v, u} R K :=
  pdr (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)

section Forget

/-! Forgetting that the realizations are perfect sends these formal de Rham periods to those of
`MotivicCoaction.Examples.Kummer`. -/

variable (K) in
@[simp]
theorem toDeRhamPeriods_onedr : toDeRhamPeriods R K (onedr R K) = Kummer.onedr R K :=
  toDeRhamPeriods_pdr (unit R K) _ _

@[simp]
theorem toDeRhamPeriods_lefdr (t : Kˣ) :
    toDeRhamPeriods R K (lefdr R t) = Kummer.lefdr R (t : K) :=
  toDeRhamPeriods_pdr (lefschetz R t) _ _

@[simp]
theorem toDeRhamPeriods_logdr (ℓ : K) (t : Kˣ) :
    toDeRhamPeriods R K (logdr R ℓ t) = Kummer.logdr R ℓ (t : K) :=
  toDeRhamPeriods_pdr (kummer R ℓ t) _ _

end Forget

section Entries

/-! The relations coming from the two morphisms identify the entries of the matrix of formal
de Rham periods of the perfect Kummer realization: `P^𝔡𝔯 = !![1^𝔡𝔯, log^𝔡𝔯; 0, 𝕃^𝔡𝔯]`. -/

theorem pdr_kummer_zero_zero (ℓ : K) (t : Kˣ) :
    pdr (kummer R ℓ t) (LinearMap.proj 0) (Pi.single 0 1) = onedr R K := by
  have h := pdr_comp (ofUnit R ℓ t) (LinearMap.proj 0) (Pi.single 0 1)
  have h₁ : (LinearMap.proj 0 : Dual R (kummer R ℓ t).dR) ∘ₗ Hom.deRham (ofUnit R ℓ t) =
      LinearMap.proj 0 := by
    ext; simp [ofUnit, Kummer.ofUnit]
  have h₂ : Hom.deRham (ofUnit R ℓ t) (Pi.single 0 1) = Pi.single 0 1 := by
    simp [ofUnit, Kummer.ofUnit]
  rw [h₁, h₂] at h
  exact h.symm

theorem pdr_kummer_one_zero (ℓ : K) (t : Kˣ) :
    pdr (kummer R ℓ t) (LinearMap.proj 1) (Pi.single 0 1) = 0 := by
  have h := pdr_comp (ofUnit R ℓ t) (LinearMap.proj 1) (Pi.single 0 1)
  have h₁ : (LinearMap.proj 1 : Dual R (kummer R ℓ t).dR) ∘ₗ Hom.deRham (ofUnit R ℓ t) = 0 := by
    ext; simp [ofUnit, Kummer.ofUnit]
  have h₂ : Hom.deRham (ofUnit R ℓ t) (Pi.single 0 1) = Pi.single 0 1 := by
    simp [ofUnit, Kummer.ofUnit]
  rw [h₁, h₂, pdr_zero_left] at h
  exact h.symm

theorem pdr_kummer_one_one (ℓ : K) (t : Kˣ) :
    pdr (kummer R ℓ t) (LinearMap.proj 1) (Pi.single 1 1) = lefdr R t := by
  have h := pdr_comp (toLefschetz R ℓ t) (LinearMap.proj 0) (Pi.single 1 1)
  have h₁ : (LinearMap.proj 0 : Dual R (lefschetz R t).dR) ∘ₗ Hom.deRham (toLefschetz R ℓ t) =
      LinearMap.proj 1 := by
    ext; simp [toLefschetz, Kummer.toLefschetz]
  have h₂ : Hom.deRham (toLefschetz R ℓ t) (Pi.single 1 1) = Pi.single 0 1 := by
    simp [toLefschetz, Kummer.toLefschetz]
  rw [h₁, h₂] at h
  exact h

/-- The coproduct of the de Rham logarithm of perfect realizations:
`Δ log^𝔡𝔯 = 1^𝔡𝔯 ⊗ log^𝔡𝔯 + log^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_logdr (ℓ : K) (t : Kˣ) :
    Coalgebra.comul (R := R) (logdr R ℓ t) =
      onedr R K ⊗ₜ[R] logdr R ℓ t + logdr R ℓ t ⊗ₜ[R] lefdr R t := by
  rw [logdr, comul_pdr (kummer R ℓ t) (Pi.basisFun R (Fin 2)), Fin.sum_univ_two]
  simp only [Pi.basisFun_apply, Realization.basisFun_coord, pdr_kummer_zero_zero,
    pdr_kummer_one_one]

/-- The de Rham Lefschetz period of perfect realizations is group-like:
`Δ 𝕃^𝔡𝔯 = 𝕃^𝔡𝔯 ⊗ 𝕃^𝔡𝔯`. -/
theorem comul_lefdr (t : Kˣ) :
    Coalgebra.comul (R := R) (lefdr R t) = lefdr R t ⊗ₜ[R] lefdr R t := by
  rw [lefdr, comul_pdr (lefschetz R t) (Pi.basisFun R (Fin 1)), Fin.sum_univ_one]
  simp only [Pi.basisFun_apply, Realization.basisFun_coord]

end Entries

section SingleValued

/-! The single-valued periods of the Kummer realization. -/

variable (σ : K →ₐ[R] K)

variable (K) in
/-- The single-valued period of `1^𝔡𝔯` is `1`. -/
@[simp]
theorem sv_onedr (σ : K →ₐ[R] K) : sv σ (onedr R K) = 1 := by
  rw [onedr, sv_pdr_ofMatrix]
  simp

/-- The single-valued period of the de Rham Lefschetz period, for an arbitrary unit `t`:
`sv (𝕃^𝔡𝔯) = σ t⁻¹ * t`. -/
theorem sv_lefdr_eq (t : Kˣ) : sv σ (lefdr R t) = σ ((t⁻¹ : Kˣ) : K) * t := by
  rw [lefdr, sv_pdr_ofMatrix]
  simp

/-- The single-valued period of the de Rham logarithm, for an arbitrary unit `t`:
`sv (log^𝔡𝔯) = ℓ - σ ℓ * (σ t⁻¹ * t)`. -/
theorem sv_logdr_eq (ℓ : K) (t : Kˣ) :
    sv σ (logdr R ℓ t) = ℓ - σ ℓ * (σ ((t⁻¹ : Kˣ) : K) * t) := by
  rw [logdr, sv_pdr_ofMatrix]
  simp [Fin.sum_univ_two, sub_eq_add_neg, mul_assoc]

/-- If `σ t = -t` for a unit `t`, then `σ t⁻¹ * t = -1`. -/
theorem map_inv_mul_of_map_eq_neg (t : Kˣ) (hσ : σ (t : K) = -t) :
    σ ((t⁻¹ : Kˣ) : K) * t = -1 := by
  have h : σ ((t⁻¹ : Kˣ) : K) * σ (t : K) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rw [hσ, mul_neg] at h
  exact neg_eq_iff_eq_neg.mp h

/-- **The single-valued period of the Lefschetz period is `-1`**, when `σ t = -t`. For complex
conjugation and `t = 2πi` this is the statement that the single-valued version of `2πi`
is `-1`. -/
theorem sv_lefdr (t : Kˣ) (hσ : σ (t : K) = -t) : sv σ (lefdr R t) = -1 := by
  rw [sv_lefdr_eq, map_inv_mul_of_map_eq_neg R σ t hσ]

/-- **The single-valued period of the logarithm is `ℓ + σ ℓ`**, when `σ t = -t`. For complex
conjugation, `ℓ = log x` and `t = 2πi` this is `log x + conj (log x) = log |x|²`. -/
theorem sv_logdr (ℓ : K) (t : Kˣ) (hσ : σ (t : K) = -t) : sv σ (logdr R ℓ t) = ℓ + σ ℓ := by
  rw [sv_logdr_eq, map_inv_mul_of_map_eq_neg R σ t hσ, mul_neg, mul_one, sub_neg_eq_add]

end SingleValued

section Complex

/-! ### The logarithm over the complex numbers

Here `R = ℚ`, `K = ℂ`, the endomorphism is complex conjugation, and the entries of the Kummer
matrix are the numbers `log x` and `2πi`. That these are the integrals of `dz / z` along a path
from `1` to `x` and along a loop around `0` is not part of the statement. -/

open Complex

/-- Complex conjugation as an endomorphism of the `ℚ`-algebra `ℂ`. -/
noncomputable def complexConj : ℂ →ₐ[ℚ] ℂ :=
  { starRingEnd ℂ with commutes' := (starRingEnd ℂ).map_rat_algebraMap }

@[simp]
theorem complexConj_apply (z : ℂ) : complexConj z = (starRingEnd ℂ) z :=
  rfl

/-- The number `2πi` as a unit of `ℂ`. -/
noncomputable def twoPiI : ℂˣ :=
  Units.mk0 (2 * Real.pi * I) two_pi_I_ne_zero

@[simp]
theorem coe_twoPiI : (twoPiI : ℂ) = 2 * Real.pi * I :=
  rfl

/-- Complex conjugation sends `2πi` to `-2πi`. -/
theorem complexConj_twoPiI : complexConj (twoPiI : ℂ) = -(twoPiI : ℂ) := by
  simp [map_ofNat]

/-- Over the complex numbers, with `t = 2πi`, the single-valued period of the Lefschetz period
is `-1`. -/
theorem sv_lefdr_complex : sv complexConj (lefdr ℚ twoPiI) = -1 :=
  sv_lefdr ℚ complexConj twoPiI complexConj_twoPiI

/-- **The single-valued logarithm is `log |x|²`.** Over the complex numbers, with `ℓ = log x` and
`t = 2πi`, the single-valued period of the de Rham logarithm of the Kummer realization is the
real number `log |x|²`. The statement is meaningful for `x ≠ 0`; for `x = 0` both sides are zero
by the conventions of Mathlib. -/
theorem sv_logdr_complex (x : ℂ) :
    sv complexConj (logdr ℚ (Complex.log x) twoPiI) = (Real.log (‖x‖ ^ 2) : ℝ) := by
  rw [sv_logdr ℚ complexConj _ twoPiI complexConj_twoPiI, complexConj_apply, Complex.add_conj,
    Complex.log_re, Real.log_pow]
  norm_cast

end Complex

end PerfectKummer

end MotivicCoaction
