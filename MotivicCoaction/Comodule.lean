/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.MatrixCoeff

/-!
# Comodules, and the comodule structure on formal matrix coefficients

Mathlib (as of `v4.36.0`) has coalgebras, bialgebras and Hopf algebras but no comodules. The
statement "motivic periods are a comodule over de Rham periods" needs the notion, so this file
gives the minimal definitions of right and left comodules over a coalgebra and nothing more. The
classes are deliberately small, so that the instances below are easy to transport to whichever
definition of a comodule lands in Mathlib.

For fibres `F`, `G` on a quiver:

* `MatrixCoeff F G` is a right comodule over the coalgebra `MatrixCoeff G G`;
* `MatrixCoeff F G` is a left comodule over the coalgebra `MatrixCoeff F F`;
* the two coactions commute (`MatrixCoeff.coact_comm`).

With `F = ω_B` and `G = ω_dR` the first of these is the motivic coaction
`Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`.

## Main definitions

* `MotivicCoaction.RightComodule`, `MotivicCoaction.LeftComodule`.

## Main statements

* `MotivicCoaction.RightComodule.coact_injective`: a coaction is injective.
* `MotivicCoaction.MatrixCoeff.instRightComodule`, `MotivicCoaction.MatrixCoeff.instLeftComodule`.
* `MotivicCoaction.MatrixCoeff.coact_comm`: the left and right coactions commute.
* `MotivicCoaction.MatrixCoeff.comul_injective`: the coaction is injective.
-/

@[expose] public section

open scoped TensorProduct

namespace MotivicCoaction

/-- A right comodule `M` over an `R`-coalgebra `A`: a linear coaction `M → M ⊗ A` that is
coassociative and counital. -/
class RightComodule (R : Type*) (A : Type*) (M : Type*) [CommSemiring R] [AddCommMonoid A]
    [Module R A] [Coalgebra R A] [AddCommMonoid M] [Module R M] where
  /-- The coaction `M → M ⊗ A`. -/
  coact : M →ₗ[R] M ⊗[R] A
  /-- Coassociativity: coacting twice is the same as coacting once and comultiplying. -/
  coassoc : (TensorProduct.assoc R M A A).toLinearMap ∘ₗ coact.rTensor A ∘ₗ coact =
    (Coalgebra.comul (R := R) (A := A)).lTensor M ∘ₗ coact
  /-- Counitality: coacting and applying the counit is the identity. -/
  lTensor_counit_comp_coact :
    (Coalgebra.counit (R := R) (A := A)).lTensor M ∘ₗ coact = (TensorProduct.mk R M R).flip 1

/-- A left comodule `M` over an `R`-coalgebra `A`: a linear coaction `M → A ⊗ M` that is
coassociative and counital. -/
class LeftComodule (R : Type*) (A : Type*) (M : Type*) [CommSemiring R] [AddCommMonoid A]
    [Module R A] [Coalgebra R A] [AddCommMonoid M] [Module R M] where
  /-- The coaction `M → A ⊗ M`. -/
  coact : M →ₗ[R] A ⊗[R] M
  /-- Coassociativity: comultiplying after coacting is the same as coacting twice. -/
  coassoc : (TensorProduct.assoc R A A M).toLinearMap ∘ₗ
      (Coalgebra.comul (R := R) (A := A)).rTensor M ∘ₗ coact = coact.lTensor A ∘ₗ coact
  /-- Counitality: coacting and applying the counit is the identity. -/
  rTensor_counit_comp_coact :
    (Coalgebra.counit (R := R) (A := A)).rTensor M ∘ₗ coact = TensorProduct.mk R R M 1

namespace RightComodule

variable {R A M : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]
  [AddCommMonoid M] [Module R M] [RightComodule R A M]

/-- The counit recovers an element from its coaction. -/
theorem rid_lTensor_counit_coact (m : M) :
    TensorProduct.rid R M
      ((Coalgebra.counit (R := R) (A := A)).lTensor M (coact (R := R) (A := A) m)) = m := by
  have h := LinearMap.congr_fun (lTensor_counit_comp_coact (R := R) (A := A) (M := M)) m
  simp only [LinearMap.comp_apply] at h
  simp [h]

/-- A coaction is injective: an element can be recovered from its coaction with the counit. -/
theorem coact_injective : Function.Injective (coact (R := R) (A := A) (M := M)) := by
  intro m m' h
  rw [← rid_lTensor_counit_coact (R := R) (A := A) m,
    ← rid_lTensor_counit_coact (R := R) (A := A) m', h]

end RightComodule

namespace MatrixCoeff

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C] (F G : Fibre R C)

/-- **Formal matrix coefficients are a right comodule** over the coalgebra of the right-hand
fibre. For `F = ω_B`, `G = ω_dR` this is the motivic coaction `Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯`. -/
noncomputable instance instRightComodule : RightComodule R (MatrixCoeff G G) (MatrixCoeff F G) where
  coact := comul F G G
  coassoc := comul_coassoc F G G G
  lTensor_counit_comp_coact := lTensor_counit_comp_comul F G

/-- **Formal matrix coefficients are a left comodule** over the coalgebra of the left-hand
fibre. -/
noncomputable instance instLeftComodule : LeftComodule R (MatrixCoeff F F) (MatrixCoeff F G) where
  coact := comul F F G
  coassoc := comul_coassoc F F F G
  rTensor_counit_comp_coact := rTensor_counit_comp_comul F G

/-- The left coaction (by matrix coefficients of `F`) and the right coaction (by matrix
coefficients of `G`) on `MatrixCoeff F G` commute, so `MatrixCoeff F G` is a bicomodule. -/
theorem coact_comm :
    (TensorProduct.assoc R (MatrixCoeff F F) (MatrixCoeff F G) (MatrixCoeff G G)).toLinearMap ∘ₗ
        (LeftComodule.coact (R := R) (A := MatrixCoeff F F) (M := MatrixCoeff F G)).rTensor
          (MatrixCoeff G G) ∘ₗ
        RightComodule.coact (R := R) (A := MatrixCoeff G G) (M := MatrixCoeff F G) =
      (RightComodule.coact (R := R) (A := MatrixCoeff G G) (M := MatrixCoeff F G)).lTensor
          (MatrixCoeff F F) ∘ₗ
        LeftComodule.coact (R := R) (A := MatrixCoeff F F) (M := MatrixCoeff F G) :=
  comul_coassoc F F G G

/-- The motivic coaction is injective. -/
theorem comul_injective : Function.Injective (comul F G G) :=
  RightComodule.coact_injective (R := R) (A := MatrixCoeff G G) (M := MatrixCoeff F G)

end MatrixCoeff

end MotivicCoaction
