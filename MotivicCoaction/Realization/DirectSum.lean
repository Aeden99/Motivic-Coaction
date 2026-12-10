/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization.Matrix
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Direct sums of realizations

The direct sum `X ⊕ Y` of two Betti–de Rham realizations has Betti module `X.B × Y.B`, de Rham
module `X.dR × Y.dR`, and as period pairing the sum of the two period pairings,

`⟨γ, (ω, ω')⟩ = ⟨γ ∘ inl, ω⟩ + ⟨γ ∘ inr, ω'⟩`.

Every functional on `X.B × Y.B` is a pair of functionals, `γ.coprod γ'`, and then
`⟨γ.coprod γ', (ω, ω')⟩ = ⟨γ, ω⟩ + ⟨γ', ω'⟩` (`MotivicCoaction.Realization.prod_period_coprod`).
In the bases obtained from bases of the summands, the period matrix of `X ⊕ Y` is therefore block
diagonal, with the period matrices of `X` and `Y` as blocks.

The inclusions and the projections of the summands are morphisms of realizations, and the
relations attached to the two inclusions make formal periods additive:

`[X ⊕ Y, γ.coprod γ', (ω, ω')]^𝔪 = [X, γ, ω]^𝔪 + [Y, γ', ω']^𝔪`,

and the same for formal de Rham periods. So a direct sum has no formal periods of its own: each of
its formal periods is a sum of formal periods of the summands, and the cross terms, a cycle of one
summand against a form of the other, vanish. Morphisms into and out of a direct sum are given by
pairs of morphisms. The zero realization, with both modules zero, has exactly one morphism to and
from every realization, and all its formal periods vanish.

Mathlib's instance `Module.Finite.prod` is not available in the part of Mathlib compiled here, so
the finiteness of `X.B × Y.B` is obtained from the product of two bases.

## Main definitions

* `MotivicCoaction.Realization.zero`: the zero realization.
* `MotivicCoaction.Realization.prod`: the direct sum of two realizations.
* `MotivicCoaction.Realization.inl`, `MotivicCoaction.Realization.inr`,
  `MotivicCoaction.Realization.fst`, `MotivicCoaction.Realization.snd`: the inclusions of the
  summands and the projections onto them.
* `MotivicCoaction.Realization.prodLift`, `MotivicCoaction.Realization.prodDesc`: the morphisms
  into and out of a direct sum given by two morphisms.

## Main statements

* `MotivicCoaction.Realization.pm_prod`, `MotivicCoaction.Realization.pm_prod_coprod`: formal
  periods of a direct sum are sums of formal periods of the summands.
* `MotivicCoaction.Realization.pdr_prod`, `MotivicCoaction.Realization.pdr_prod_coprod`: the same
  for formal de Rham periods.
* `MotivicCoaction.Realization.pm_zero_realization`: the formal periods of the zero realization
  vanish.
-/

@[expose] public section

open Module CategoryTheory

namespace MotivicCoaction

namespace Realization

universe u v w

variable {R : Type u} {K : Type v} [CommRing R] [AddCommGroup K] [Module R K]

section Zero

variable (R K) in
/-- The zero realization: both modules are zero, and so is the period pairing. -/
abbrev zero : Realization.{u, v, w} R K where
  B := PUnit
  dR := PUnit
  period := 0

/-- The morphism from a realization to the zero realization. -/
def toZero (X : Realization.{u, v, w} R K) : X ⟶ zero R K where
  betti := 0
  deRham := 0
  period_comp γ ω := by simp

/-- The morphism from the zero realization to a realization. -/
def fromZero (X : Realization.{u, v, w} R K) : zero R K ⟶ X where
  betti := 0
  deRham := 0
  period_comp γ ω := by simp

/-- There is only one morphism to the zero realization. -/
theorem toZero_unique {X : Realization.{u, v, w} R K} (f : X ⟶ zero R K) : f = toZero X :=
  Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
    (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- There is only one morphism from the zero realization. -/
theorem fromZero_unique {X : Realization.{u, v, w} R K} (f : zero R K ⟶ X) : f = fromZero X :=
  Hom.ext (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])
    (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero])

/-- The formal periods of the zero realization vanish. -/
@[simp]
theorem pm_zero_realization (γ : Dual R (zero.{u, v, w} R K).B) (ω : (zero.{u, v, w} R K).dR) :
    pm (zero R K) γ ω = 0 := by
  rw [Subsingleton.elim ω 0, pm_zero_right]

/-- The formal de Rham periods of the zero realization vanish. -/
@[simp]
theorem pdr_zero_realization (η : Dual R (zero.{u, v, w} R K).dR)
    (ω : (zero.{u, v, w} R K).dR) : pdr (zero R K) η ω = 0 := by
  rw [Subsingleton.elim ω 0, pdr_zero_right]

end Zero

section Prod

variable (X Y : Realization.{u, v, w} R K)

/-- The period pairing of the direct sum, `⟨γ, (ω, ω')⟩ = ⟨γ ∘ inl, ω⟩ + ⟨γ ∘ inr, ω'⟩`. -/
def prodPairing : Dual R (X.B × Y.B) →ₗ[R] X.dR × Y.dR →ₗ[R] K :=
  (X.period ∘ₗ (LinearMap.inl R X.B Y.B).dualMap).compl₂ (LinearMap.fst R X.dR Y.dR) +
    (Y.period ∘ₗ (LinearMap.inr R X.B Y.B).dualMap).compl₂ (LinearMap.snd R X.dR Y.dR)

@[simp]
theorem prodPairing_apply (γ : Dual R (X.B × Y.B)) (ω : X.dR) (ω' : Y.dR) :
    prodPairing X Y γ (ω, ω') =
      X.period (γ ∘ₗ LinearMap.inl R X.B Y.B) ω + Y.period (γ ∘ₗ LinearMap.inr R X.B Y.B) ω' :=
  rfl

/-- **The direct sum of two realizations**: the Betti and de Rham modules are the products, and
the period pairing is the sum of the two period pairings. -/
noncomputable abbrev prod : Realization.{u, v, w} R K where
  B := X.B × Y.B
  dR := X.dR × Y.dR
  finiteB := Module.Finite.of_basis ((Free.chooseBasis R X.B).prod (Free.chooseBasis R Y.B))
  finiteDR := Module.Finite.of_basis ((Free.chooseBasis R X.dR).prod (Free.chooseBasis R Y.dR))
  period := prodPairing X Y

/-- The period pairing of a direct sum on a pair of cycles and a pair of forms is the sum of the
periods: `⟨γ.coprod γ', (ω, ω')⟩ = ⟨γ, ω⟩ + ⟨γ', ω'⟩`. -/
theorem prod_period_coprod (γ : Dual R X.B) (γ' : Dual R Y.B) (ω : X.dR) (ω' : Y.dR) :
    (X.prod Y).period (γ.coprod γ') (ω, ω') = X.period γ ω + Y.period γ' ω' := by
  change prodPairing X Y (γ.coprod γ') (ω, ω') = _
  rw [prodPairing_apply, LinearMap.coprod_inl, LinearMap.coprod_inr]

/-- The inclusion of the first summand of a direct sum. -/
def inl : X ⟶ X.prod Y where
  betti := LinearMap.inl R X.B Y.B
  deRham := LinearMap.inl R X.dR Y.dR
  period_comp γ ω := by
    change _ = prodPairing X Y γ (ω, 0)
    rw [prodPairing_apply, map_zero, add_zero]

/-- The inclusion of the second summand of a direct sum. -/
def inr : Y ⟶ X.prod Y where
  betti := LinearMap.inr R X.B Y.B
  deRham := LinearMap.inr R X.dR Y.dR
  period_comp γ ω := by
    change _ = prodPairing X Y γ (0, ω)
    rw [prodPairing_apply, map_zero, zero_add]

/-- The projection of a direct sum onto its first summand. -/
def fst : X.prod Y ⟶ X where
  betti := LinearMap.fst R X.B Y.B
  deRham := LinearMap.fst R X.dR Y.dR
  period_comp γ ω := by
    obtain ⟨ω, ω'⟩ := ω
    change prodPairing X Y (γ ∘ₗ LinearMap.fst R X.B Y.B) (ω, ω') = X.period γ ω
    rw [prodPairing_apply, LinearMap.comp_assoc, LinearMap.fst_comp_inl, LinearMap.comp_id,
      LinearMap.comp_assoc, LinearMap.fst_comp_inr, LinearMap.comp_zero, map_zero,
      LinearMap.zero_apply, add_zero]

/-- The projection of a direct sum onto its second summand. -/
def snd : X.prod Y ⟶ Y where
  betti := LinearMap.snd R X.B Y.B
  deRham := LinearMap.snd R X.dR Y.dR
  period_comp γ ω := by
    obtain ⟨ω, ω'⟩ := ω
    change prodPairing X Y (γ ∘ₗ LinearMap.snd R X.B Y.B) (ω, ω') = Y.period γ ω'
    rw [prodPairing_apply, LinearMap.comp_assoc, LinearMap.snd_comp_inl, LinearMap.comp_zero,
      map_zero, LinearMap.zero_apply, zero_add, LinearMap.comp_assoc, LinearMap.snd_comp_inr,
      LinearMap.comp_id]

@[simp]
theorem inl_fst : inl X Y ≫ fst X Y = 𝟙 X :=
  Hom.ext (LinearMap.fst_comp_inl R X.B Y.B) (LinearMap.fst_comp_inl R X.dR Y.dR)

@[simp]
theorem inr_snd : inr X Y ≫ snd X Y = 𝟙 Y :=
  Hom.ext (LinearMap.snd_comp_inr R X.B Y.B) (LinearMap.snd_comp_inr R X.dR Y.dR)

variable {X Y}

/-- The morphism into a direct sum given by two morphisms into the summands. -/
def prodLift {Z : Realization.{u, v, w} R K} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ X.prod Y where
  betti := (Hom.betti f).prod (Hom.betti g)
  deRham := (Hom.deRham f).prod (Hom.deRham g)
  period_comp γ ω := by
    have h : γ ∘ₗ (Hom.betti f).prod (Hom.betti g) =
        (γ ∘ₗ LinearMap.inl R X.B Y.B) ∘ₗ Hom.betti f +
          (γ ∘ₗ LinearMap.inr R X.B Y.B) ∘ₗ Hom.betti g := by
      refine LinearMap.ext fun z => ?_
      change γ (Hom.betti f z, Hom.betti g z) = γ (Hom.betti f z, 0) + γ (0, Hom.betti g z)
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    change _ = prodPairing X Y γ (Hom.deRham f ω, Hom.deRham g ω)
    rw [h, map_add, LinearMap.add_apply, prodPairing_apply, Hom.period_comp, Hom.period_comp]

/-- The morphism out of a direct sum given by two morphisms out of the summands. -/
def prodDesc {Z : Realization.{u, v, w} R K} (f : X ⟶ Z) (g : Y ⟶ Z) : X.prod Y ⟶ Z where
  betti := (Hom.betti f).coprod (Hom.betti g)
  deRham := (Hom.deRham f).coprod (Hom.deRham g)
  period_comp γ ω := by
    obtain ⟨ω, ω'⟩ := ω
    change prodPairing X Y (γ ∘ₗ (Hom.betti f).coprod (Hom.betti g)) (ω, ω') =
      Z.period γ (Hom.deRham f ω + Hom.deRham g ω')
    rw [prodPairing_apply, LinearMap.comp_assoc, LinearMap.coprod_inl, LinearMap.comp_assoc,
      LinearMap.coprod_inr, Hom.period_comp, Hom.period_comp, map_add]

@[simp]
theorem prodLift_fst {Z : Realization.{u, v, w} R K} (f : Z ⟶ X) (g : Z ⟶ Y) :
    prodLift f g ≫ fst X Y = f :=
  Hom.ext (LinearMap.fst_prod _ _) (LinearMap.fst_prod _ _)

@[simp]
theorem prodLift_snd {Z : Realization.{u, v, w} R K} (f : Z ⟶ X) (g : Z ⟶ Y) :
    prodLift f g ≫ snd X Y = g :=
  Hom.ext (LinearMap.snd_prod _ _) (LinearMap.snd_prod _ _)

@[simp]
theorem inl_prodDesc {Z : Realization.{u, v, w} R K} (f : X ⟶ Z) (g : Y ⟶ Z) :
    inl X Y ≫ prodDesc f g = f :=
  Hom.ext (LinearMap.coprod_inl _ _) (LinearMap.coprod_inl _ _)

@[simp]
theorem inr_prodDesc {Z : Realization.{u, v, w} R K} (f : X ⟶ Z) (g : Y ⟶ Z) :
    inr X Y ≫ prodDesc f g = g :=
  Hom.ext (LinearMap.coprod_inr _ _) (LinearMap.coprod_inr _ _)

variable (X Y)

/-- **Formal periods of a direct sum are sums of formal periods of the summands**:
`[X ⊕ Y, δ, (ω, ω')]^𝔪 = [X, δ ∘ inl, ω]^𝔪 + [Y, δ ∘ inr, ω']^𝔪`. -/
theorem pm_prod (δ : Dual R (X.B × Y.B)) (ω : X.dR) (ω' : Y.dR) :
    pm (X.prod Y) δ (ω, ω') =
      pm X (δ ∘ₗ LinearMap.inl R X.B Y.B) ω + pm Y (δ ∘ₗ LinearMap.inr R X.B Y.B) ω' := by
  have h : ((ω, ω') : X.dR × Y.dR) = (ω, 0) + (0, ω') := by simp
  rw [h, pm_add_right]
  exact congrArg₂ (· + ·) (pm_comp (inl X Y) δ ω).symm (pm_comp (inr X Y) δ ω').symm

/-- **Additivity of formal periods**:
`[X ⊕ Y, γ.coprod γ', (ω, ω')]^𝔪 = [X, γ, ω]^𝔪 + [Y, γ', ω']^𝔪`. -/
theorem pm_prod_coprod (γ : Dual R X.B) (γ' : Dual R Y.B) (ω : X.dR) (ω' : Y.dR) :
    pm (X.prod Y) (γ.coprod γ') (ω, ω') = pm X γ ω + pm Y γ' ω' := by
  rw [pm_prod, LinearMap.coprod_inl, LinearMap.coprod_inr]

/-- Formal de Rham periods of a direct sum are sums of formal de Rham periods of the summands:
`[X ⊕ Y, ε, (ω, ω')]^𝔡𝔯 = [X, ε ∘ inl, ω]^𝔡𝔯 + [Y, ε ∘ inr, ω']^𝔡𝔯`. -/
theorem pdr_prod (ε : Dual R (X.dR × Y.dR)) (ω : X.dR) (ω' : Y.dR) :
    pdr (X.prod Y) ε (ω, ω') =
      pdr X (ε ∘ₗ LinearMap.inl R X.dR Y.dR) ω + pdr Y (ε ∘ₗ LinearMap.inr R X.dR Y.dR) ω' := by
  have h : ((ω, ω') : X.dR × Y.dR) = (ω, 0) + (0, ω') := by simp
  rw [h, pdr_add_right]
  exact congrArg₂ (· + ·) (pdr_comp (inl X Y) ε ω).symm (pdr_comp (inr X Y) ε ω').symm

/-- **Additivity of formal de Rham periods**:
`[X ⊕ Y, η.coprod η', (ω, ω')]^𝔡𝔯 = [X, η, ω]^𝔡𝔯 + [Y, η', ω']^𝔡𝔯`. -/
theorem pdr_prod_coprod (η : Dual R X.dR) (η' : Dual R Y.dR) (ω : X.dR) (ω' : Y.dR) :
    pdr (X.prod Y) (η.coprod η') (ω, ω') = pdr X η ω + pdr Y η' ω' := by
  rw [pdr_prod, LinearMap.coprod_inl, LinearMap.coprod_inr]

end Prod

end Realization

end MotivicCoaction
