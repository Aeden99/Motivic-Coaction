/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Comodule
public import MotivicCoaction.Period
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Betti–de Rham realizations and their formal periods

This file supplies a concrete category on which the abstract constructions of
`MotivicCoaction.MatrixCoeff` can be run. A *Betti–de Rham realization* over `R` with periods in
`K` consists of

* a finite free `R`-module `B` (Betti cohomology),
* a finite free `R`-module `dR` (de Rham cohomology),
* a pairing `period : B* × dR → K`, read as `(γ, ω) ↦ ∫_γ ω`.

A morphism is a pair of linear maps respecting the pairings. The typical case is `R = ℚ`, `K = ℂ`.
There are two fibres, `bettiFibre` and `deRhamFibre`, and the period pairings form a comparison
between them.

The formal periods of this category are `Periods R K = MatrixCoeff bettiFibre deRhamFibre`, and
`DeRhamPeriods R K = MatrixCoeff deRhamFibre deRhamFibre` is a coalgebra coacting on them.

**What this is and is not.** The objects here carry no Hodge or weight filtration and are not
required to come from geometry, so this category has far more objects and morphisms than any
category of motives, and `Periods R K` is *not* the ring of motivic periods `𝒫^𝔪`. It is the
simplest receptacle: a realization functor `Φ` from a category of motives induces, through
`MatrixCoeff.map`, a linear map from the motivic periods of that category to `Periods R K`, which
is compatible with the coaction and with the period map. Identities proved here using only
morphisms that exist motivically are therefore images of motivic identities.

## Main definitions

* `MotivicCoaction.Realization`: a Betti–de Rham realization, and its category structure.
* `MotivicCoaction.Realization.bettiFibre`, `MotivicCoaction.Realization.deRhamFibre`.
* `MotivicCoaction.Realization.Periods`, `MotivicCoaction.Realization.DeRhamPeriods`.
* `MotivicCoaction.Realization.pm`, `MotivicCoaction.Realization.pdr`: the generators
  `[X, γ, ω]^𝔪` and `[X, η, ω]^𝔡𝔯`.
* `MotivicCoaction.Realization.per`, `MotivicCoaction.Realization.coaction`.
* `MotivicCoaction.Realization.ofMatrix`: the realization with a given period matrix.

## Main statements

* `MotivicCoaction.Realization.coaction_pm`: `Δ [X, γ, ω]^𝔪 = ∑ i, [X, γ, eᵢ]^𝔪 ⊗ [X, eᵢ*, ω]^𝔡𝔯`.
* `MotivicCoaction.Realization.per_pm_ofMatrix`: the periods of `ofMatrix R P` are the entries
  of `P`.
* `MotivicCoaction.Realization.coaction_pm_ofMatrix`: `Δ P^𝔪 = P^𝔪 ⊗ P^𝔡𝔯` as matrices.
* `MotivicCoaction.Realization.per_comp_apply`: the period map twisted by a point of the de Rham
  side is computed by the coaction.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

universe u v w w'

/-- A Betti–de Rham realization over `R` with periods in `K`: two finite free `R`-modules and a
pairing between the dual of the first and the second with values in `K`. -/
structure Realization (R : Type u) (K : Type v) [CommRing R] [AddCommGroup K] [Module R K] where
  /-- The Betti module. Its dual is where cycles live. -/
  B : Type w
  /-- The de Rham module, where differential forms live. -/
  dR : Type w
  [addCommGroupB : AddCommGroup B]
  [moduleB : Module R B]
  [freeB : Module.Free R B]
  [finiteB : Module.Finite R B]
  [addCommGroupDR : AddCommGroup dR]
  [moduleDR : Module R dR]
  [freeDR : Module.Free R dR]
  [finiteDR : Module.Finite R dR]
  /-- The period pairing `(γ, ω) ↦ ∫_γ ω`. -/
  period : Dual R B →ₗ[R] dR →ₗ[R] K

namespace Realization

attribute [instance] addCommGroupB moduleB freeB finiteB addCommGroupDR moduleDR freeDR finiteDR

variable {R : Type u} {K : Type v} [CommRing R] [AddCommGroup K] [Module R K]

/-- A morphism of realizations: linear maps on the Betti and on the de Rham side that respect the
period pairings. -/
@[ext]
structure Hom (X Y : Realization.{u, v, w} R K) where
  /-- The map on Betti modules. -/
  betti : X.B →ₗ[R] Y.B
  /-- The map on de Rham modules. -/
  deRham : X.dR →ₗ[R] Y.dR
  /-- Compatibility with periods: `∫_{f^* γ} ω = ∫_γ f_* ω`. -/
  period_comp : ∀ (γ : Dual R Y.B) (ω : X.dR), X.period (γ ∘ₗ betti) ω = Y.period γ (deRham ω)

instance : Category (Realization.{u, v, w} R K) where
  Hom := Hom
  id X := ⟨LinearMap.id, LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨g.betti ∘ₗ f.betti, g.deRham ∘ₗ f.deRham, fun γ ω => by
    rw [← LinearMap.comp_assoc, f.period_comp, g.period_comp, LinearMap.comp_apply]⟩
  id_comp _ := Hom.ext (LinearMap.comp_id _) (LinearMap.comp_id _)
  comp_id _ := Hom.ext (LinearMap.id_comp _) (LinearMap.id_comp _)
  assoc _ _ _ := Hom.ext (LinearMap.comp_assoc _ _ _) (LinearMap.comp_assoc _ _ _)

section Fibres

variable (R K)

/-- The Betti fibre: a realization goes to its Betti module. -/
abbrev bettiFibre : Fibre R (Realization.{u, v, w} R K) where
  obj X := X.B
  map f := Hom.betti f

/-- The de Rham fibre: a realization goes to its de Rham module. -/
abbrev deRhamFibre : Fibre R (Realization.{u, v, w} R K) where
  obj X := X.dR
  map f := Hom.deRham f

/-- The period pairings form a comparison between the Betti and the de Rham fibre. -/
def comparison : Comparison (bettiFibre.{u, v, w} R K) (deRhamFibre R K) K where
  pairing X := X.period
  pairing_comp f γ ω := Hom.period_comp f γ ω

/-- The formal periods of the category of realizations: generators `[X, γ, ω]^𝔪` with `γ` a
functional on the Betti module and `ω` in the de Rham module. For a category of motives mapping
to realizations, the same construction applied to that category gives its ring of motivic periods
`𝒫^𝔪`, and `MatrixCoeff.map` maps it here. -/
abbrev Periods : Type _ :=
  MatrixCoeff (bettiFibre.{u, v, w} R K) (deRhamFibre R K)

/-- The formal de Rham periods of the category of realizations: generators `[X, η, ω]^𝔡𝔯` with `η` a
functional on the de Rham module and `ω` in the de Rham module. They form a coalgebra. -/
abbrev DeRhamPeriods : Type _ :=
  MatrixCoeff (deRhamFibre.{u, v, w} R K) (deRhamFibre R K)

end Fibres

/-- The formal period `[X, γ, ω]^𝔪`. -/
noncomputable def pm (X : Realization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    Periods R K :=
  MatrixCoeff.mk (bettiFibre R K) (deRhamFibre R K) X γ ω

/-- The formal de Rham period `[X, η, ω]^𝔡𝔯`. -/
noncomputable def pdr (X : Realization.{u, v, w} R K) (η : Dual R X.dR) (ω : X.dR) :
    DeRhamPeriods R K :=
  MatrixCoeff.mk (deRhamFibre R K) (deRhamFibre R K) X η ω

variable (R K) in
/-- The period map: `[X, γ, ω]^𝔪 ↦ ∫_γ ω`. -/
noncomputable def per : Periods.{u, v, w} R K →ₗ[R] K :=
  (comparison R K).per

variable (R K) in
/-- The coaction of formal de Rham periods on formal periods,
`Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`. -/
noncomputable def coaction :
    Periods.{u, v, w} R K →ₗ[R] Periods R K ⊗[R] DeRhamPeriods R K :=
  MatrixCoeff.comul (bettiFibre R K) (deRhamFibre R K) (deRhamFibre R K)

/-- The coaction is the coaction of the right comodule structure of `Periods R K` over the
coalgebra `DeRhamPeriods R K`. -/
theorem coaction_eq_coact :
    coaction.{u, v, w} R K =
      RightComodule.coact (R := R) (A := DeRhamPeriods R K) (M := Periods R K) :=
  rfl

@[simp]
theorem per_pm (X : Realization.{u, v, w} R K) (γ : Dual R X.B) (ω : X.dR) :
    per R K (pm X γ ω) = X.period γ ω :=
  Comparison.per_mk (comparison R K) X γ ω

@[simp]
theorem pm_zero_left (X : Realization.{u, v, w} R K) (ω : X.dR) : pm X 0 ω = 0 :=
  MatrixCoeff.mk_zero_left (F := bettiFibre R K) (G := deRhamFibre R K) X ω

@[simp]
theorem pm_zero_right (X : Realization.{u, v, w} R K) (γ : Dual R X.B) : pm X γ 0 = 0 :=
  MatrixCoeff.mk_zero_right (F := bettiFibre R K) (G := deRhamFibre R K) X γ

@[simp]
theorem pdr_zero_left (X : Realization.{u, v, w} R K) (ω : X.dR) : pdr X 0 ω = 0 :=
  MatrixCoeff.mk_zero_left (F := deRhamFibre R K) (G := deRhamFibre R K) X ω

@[simp]
theorem pdr_zero_right (X : Realization.{u, v, w} R K) (η : Dual R X.dR) : pdr X η 0 = 0 :=
  MatrixCoeff.mk_zero_right (F := deRhamFibre R K) (G := deRhamFibre R K) X η

/-- A morphism can be moved from the cycle to the form. -/
theorem pm_comp {X Y : Realization.{u, v, w} R K} (f : X ⟶ Y) (γ : Dual R Y.B) (ω : X.dR) :
    pm X (γ ∘ₗ Hom.betti f) ω = pm Y γ (Hom.deRham f ω) :=
  MatrixCoeff.mk_comp (F := bettiFibre R K) (G := deRhamFibre R K) f γ ω

/-- A morphism can be moved from the functional to the form. -/
theorem pdr_comp {X Y : Realization.{u, v, w} R K} (f : X ⟶ Y) (η : Dual R Y.dR)
    (ω : X.dR) : pdr X (η ∘ₗ Hom.deRham f) ω = pdr Y η (Hom.deRham f ω) :=
  MatrixCoeff.mk_comp (F := deRhamFibre R K) (G := deRhamFibre R K) f η ω

/-- **The coaction formula** for formal periods of realizations, in any basis `(bᵢ)` of the
de Rham module: `Δ [X, γ, ω]^𝔪 = ∑ i, [X, γ, bᵢ]^𝔪 ⊗ [X, bᵢ*, ω]^𝔡𝔯`. -/
theorem coaction_pm (X : Realization.{u, v, w} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.dR) (γ : Dual R X.B) (ω : X.dR) :
    coaction R K (pm X γ ω) = ∑ i, pm X γ (b i) ⊗ₜ[R] pdr X (b.coord i) ω :=
  MatrixCoeff.comul_mk (F := bettiFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) b γ ω

/-- The comultiplication of formal de Rham periods, in any basis of the de Rham module. -/
theorem comul_pdr (X : Realization.{u, v, w} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.dR) (η : Dual R X.dR) (ω : X.dR) :
    Coalgebra.comul (R := R) (pdr X η ω) = ∑ i, pdr X η (b i) ⊗ₜ[R] pdr X (b.coord i) ω :=
  MatrixCoeff.comul_mk (F := deRhamFibre R K) (G := deRhamFibre R K) (H := deRhamFibre R K) b η ω

/-- The counit of formal de Rham periods evaluates the functional on the form. -/
@[simp]
theorem counit_pdr (X : Realization.{u, v, w} R K) (η : Dual R X.dR) (ω : X.dR) :
    Coalgebra.counit (R := R) (pdr X η ω) = η ω :=
  MatrixCoeff.counit_mk (F := deRhamFibre R K) X η ω

section Matrix

variable {m n : Type w'} [Fintype m] [Fintype n] [DecidableEq m]

variable (R) in
/-- The pairing between `(m → R)*` and `n → R` with matrix `P`:
`⟨γ, ω⟩ = ∑ i j, (γ eᵢ * ω j) • P i j`. -/
noncomputable def matrixPairing (P : m → n → K) : Dual R (m → R) →ₗ[R] (n → R) →ₗ[R] K :=
  LinearMap.mk₂ R (fun γ ω => ∑ i, ∑ j, (γ (Pi.single i 1) * ω j) • P i j)
    (fun γ γ' ω => by simp [add_mul, add_smul, Finset.sum_add_distrib])
    (fun r γ ω => by simp [mul_assoc, mul_smul, Finset.smul_sum])
    (fun γ ω ω' => by simp [mul_add, add_smul, Finset.sum_add_distrib])
    (fun r γ ω => by simp [mul_left_comm, mul_smul, Finset.smul_sum])

theorem matrixPairing_apply (P : m → n → K) (γ : Dual R (m → R)) (ω : n → R) :
    matrixPairing R P γ ω = ∑ i, ∑ j, (γ (Pi.single i 1) * ω j) • P i j :=
  rfl

/-- The pairing of the `i`-th coordinate functional with the `j`-th basis vector is the entry
`P i j`. -/
@[simp]
theorem matrixPairing_proj_single [DecidableEq n] (P : m → n → K) (i : m) (j : n) :
    matrixPairing R P (LinearMap.proj i) (Pi.single j 1) = P i j := by
  simp [matrixPairing_apply, Pi.single_apply]

variable (R) in
/-- The realization with Betti module `m → R`, de Rham module `n → R` and period matrix `P`: the
`i`-th coordinate functional `LinearMap.proj i` plays the role of the `i`-th cycle `γᵢ`, the
basis vector `Pi.single j 1` that of the `j`-th form `ωⱼ`, and `∫_{γᵢ} ωⱼ = P i j`. -/
noncomputable abbrev ofMatrix (P : m → n → K) : Realization R K where
  B := m → R
  dR := n → R
  period := matrixPairing R P

omit [Fintype n] [Fintype m] [DecidableEq m] in
/-- The coordinate functionals of the standard basis are the coordinate projections. -/
theorem basisFun_coord [Finite n] (j : n) : (Pi.basisFun R n).coord j = LinearMap.proj j :=
  LinearMap.ext fun x => by simp [Basis.coord_apply]

variable [DecidableEq n]

/-- **The periods of a matrix realization are the entries of its matrix.** -/
theorem per_pm_ofMatrix (P : m → n → K) (i : m) (j : n) :
    per R K (pm (ofMatrix R P) (LinearMap.proj i) (Pi.single j 1)) = P i j := by
  simp

/-- **The coaction on a matrix realization is matrix multiplication**: writing
`P^𝔪 i j = [γᵢ, ωⱼ]^𝔪` and `P^𝔡𝔯 k j = [ωₖ*, ωⱼ]^𝔡𝔯`, one has `Δ P^𝔪 = P^𝔪 ⊗ P^𝔡𝔯`. -/
theorem coaction_pm_ofMatrix (P : m → n → K) (i : m) (j : n) :
    coaction R K (pm (ofMatrix R P) (LinearMap.proj i) (Pi.single j 1)) =
      ∑ k, pm (ofMatrix R P) (LinearMap.proj i) (Pi.single k 1) ⊗ₜ[R]
        pdr (ofMatrix R P) (LinearMap.proj k) (Pi.single j 1) := by
  rw [coaction_pm (ofMatrix R P) (Pi.basisFun R n)]
  simp only [Pi.basisFun_apply, basisFun_coord]

/-- The comultiplication of the de Rham periods of a matrix realization is matrix
multiplication: `Δ P^𝔡𝔯 = P^𝔡𝔯 ⊗ P^𝔡𝔯`. -/
theorem comul_pdr_ofMatrix (P : m → n → K) (i j : n) :
    Coalgebra.comul (R := R) (pdr (ofMatrix R P) (LinearMap.proj i) (Pi.single j 1)) =
      ∑ k, pdr (ofMatrix R P) (LinearMap.proj i) (Pi.single k 1) ⊗ₜ[R]
        pdr (ofMatrix R P) (LinearMap.proj k) (Pi.single j 1) := by
  rw [comul_pdr (ofMatrix R P) (Pi.basisFun R n)]
  simp only [Pi.basisFun_apply, basisFun_coord]

/-- The counit of the de Rham periods of a matrix realization is the identity matrix. -/
theorem counit_pdr_ofMatrix (P : m → n → K) (i j : n) :
    Coalgebra.counit (R := R) (pdr (ofMatrix R P) (LinearMap.proj i) (Pi.single j 1)) =
      if i = j then 1 else 0 := by
  simp [Pi.single_apply]

end Matrix

section Twist

variable {K : Type v} [CommRing K] [Algebra R K]

/-- **Twisting the comparison by a point of the de Rham side.** If `d` is a comparison of the
de Rham fibre with itself, the period map of the twisted comparison is obtained from the coaction:
apply `Δ`, take the period of the left factor, evaluate `d` on the right factor, and multiply. -/
theorem per_comp_apply (d : Comparison (deRhamFibre.{u, v, w} R K) (deRhamFibre R K) K)
    (x : Periods R K) :
    ((comparison R K).comp d).per x =
      LinearMap.mul' R K (TensorProduct.map (per R K) d.per (coaction R K x)) := by
  rw [Comparison.per_comp]
  rfl

end Twist

end Realization

end MotivicCoaction
