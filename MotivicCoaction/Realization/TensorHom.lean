/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization.Tensor
public import Mathlib.CategoryTheory.Iso

/-!
# Morphisms between tensor products of realizations

The tensor product of Betti–de Rham realizations (`MotivicCoaction.Realization.tensor`) is
functorial, and it is associative, unital and symmetric up to the isomorphisms constructed in
this file. On the Betti side and on the de Rham side these morphisms are the corresponding maps
between tensor products of modules, namely `TensorProduct.map`, `TensorProduct.assoc`,
`TensorProduct.lid`, `TensorProduct.rid` and `TensorProduct.comm`. What has to be proved is that
they respect the period pairings. By `MotivicCoaction.Realization.dual_tensor_hom_ext₂` it is
enough to check this on functionals of the form `γ ⊠ γ'` and on pure tensors `ω ⊗ ω'`, where it
reduces to the associativity, the commutativity and the unit law of the multiplication of `K`.

Applied to these morphisms, the defining relation `[X, γ ∘ f, ω]^𝔪 = [Y, γ, f ω]^𝔪` of formal
periods shows that the formal period `[X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪` is compatible with morphisms in
both variables, symmetric, associative, and unchanged by tensoring with the unit. These are the
relations behind a commutative product `[X, γ, ω]^𝔪 * [Y, γ', ω']^𝔪 = [X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪`
on formal periods. Neither that product nor a monoidal category structure is defined here, and
the coherence identities between the morphisms (naturality, pentagon, triangle, hexagon) are not
proved.

## Main definitions

* `MotivicCoaction.Realization.tensorHom`, `MotivicCoaction.Realization.whiskerRight`,
  `MotivicCoaction.Realization.whiskerLeft`: the tensor product of two morphisms, and of a
  morphism with a realization.
* `MotivicCoaction.Realization.isoOfLinearEquiv`: the isomorphism of realizations given by two
  linear equivalences that respect the period pairings.
* `MotivicCoaction.Realization.associator`, `MotivicCoaction.Realization.associatorInv`: the
  morphisms `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` and back.
* `MotivicCoaction.Realization.leftUnitor`, `MotivicCoaction.Realization.rightUnitor`: the
  morphisms `𝟙 ⊗ X ⟶ X` and `X ⊗ 𝟙 ⟶ X`, with inverses `leftUnitorInv` and `rightUnitorInv`.
* `MotivicCoaction.Realization.braiding`: the morphism `X ⊗ Y ⟶ Y ⊗ X`.
* `MotivicCoaction.Realization.associatorIso`, `MotivicCoaction.Realization.leftUnitorIso`,
  `MotivicCoaction.Realization.rightUnitorIso`, `MotivicCoaction.Realization.braidingIso`: the
  same morphisms as isomorphisms in the category of realizations.

## Main statements

* `MotivicCoaction.Realization.id_tensorHom_id`,
  `MotivicCoaction.Realization.tensorHom_comp_tensorHom`: the tensor product of morphisms is
  functorial.
* `MotivicCoaction.Realization.pm_tensor_comp`, `MotivicCoaction.Realization.pm_tensor_comm`,
  `MotivicCoaction.Realization.pm_tensor_assoc`,
  `MotivicCoaction.Realization.pm_tensorUnit_tensor`,
  `MotivicCoaction.Realization.pm_tensor_tensorUnit`: the relations between formal periods of
  tensor products, and their analogues `pdr_tensor_comp` and so on for formal de Rham periods.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

namespace Realization

universe u v w

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Functoriality

/-! ### The tensor product of morphisms -/

variable {X X' X'' Y Y' Y'' : Realization.{u, v, w} R K}

/-- The tensor product of two morphisms of realizations: the tensor product of the linear maps on
the Betti side and on the de Rham side. -/
def tensorHom (f : X ⟶ X') (g : Y ⟶ Y') : X.tensor Y ⟶ X'.tensor Y' where
  betti := TensorProduct.map (Hom.betti f) (Hom.betti g)
  deRham := TensorProduct.map (Hom.deRham f) (Hom.deRham g)
  period_comp γ ω := by
    have h : (X.tensor Y).period ∘ₗ (TensorProduct.map (Hom.betti f) (Hom.betti g)).dualMap =
        (X'.tensor Y').period.compl₂ (TensorProduct.map (Hom.deRham f) (Hom.deRham g)) :=
      dual_tensor_hom_ext₂ fun γ₁ γ₂ ω₁ ω₂ => by
        rw [LinearMap.comp_apply, LinearMap.dualMap_apply', dualDistrib_comp_map,
          LinearMap.compl₂_apply, TensorProduct.map_tmul, tensor_period_dualDistrib_tmul,
          tensor_period_dualDistrib_tmul, Hom.period_comp, Hom.period_comp]
    exact LinearMap.congr_fun₂ h γ ω

@[simp]
theorem tensorHom_betti (f : X ⟶ X') (g : Y ⟶ Y') :
    Hom.betti (tensorHom f g) = TensorProduct.map (Hom.betti f) (Hom.betti g) :=
  rfl

@[simp]
theorem tensorHom_deRham (f : X ⟶ X') (g : Y ⟶ Y') :
    Hom.deRham (tensorHom f g) = TensorProduct.map (Hom.deRham f) (Hom.deRham g) :=
  rfl

/-- The tensor product of two identities is the identity. -/
theorem id_tensorHom_id (X Y : Realization.{u, v, w} R K) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (X.tensor Y) :=
  Hom.ext TensorProduct.map_id TensorProduct.map_id

/-- The tensor product of morphisms is compatible with composition. -/
theorem tensorHom_comp_tensorHom (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (g₁ : X' ⟶ X'') (g₂ : Y' ⟶ Y'') :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  Hom.ext (TensorProduct.map_comp _ _ _ _).symm (TensorProduct.map_comp _ _ _ _).symm

/-- Tensoring a morphism with a realization on the right. -/
def whiskerRight (f : X ⟶ X') (Y : Realization.{u, v, w} R K) : X.tensor Y ⟶ X'.tensor Y where
  betti := (Hom.betti f).rTensor Y.B
  deRham := (Hom.deRham f).rTensor Y.dR
  period_comp := Hom.period_comp (tensorHom f (𝟙 Y))

/-- Tensoring a morphism with a realization on the left. -/
def whiskerLeft (X : Realization.{u, v, w} R K) (g : Y ⟶ Y') : X.tensor Y ⟶ X.tensor Y' where
  betti := (Hom.betti g).lTensor X.B
  deRham := (Hom.deRham g).lTensor X.dR
  period_comp := Hom.period_comp (tensorHom (𝟙 X) g)

@[simp]
theorem whiskerRight_betti (f : X ⟶ X') (Y : Realization.{u, v, w} R K) :
    Hom.betti (whiskerRight f Y) = (Hom.betti f).rTensor Y.B :=
  rfl

@[simp]
theorem whiskerRight_deRham (f : X ⟶ X') (Y : Realization.{u, v, w} R K) :
    Hom.deRham (whiskerRight f Y) = (Hom.deRham f).rTensor Y.dR :=
  rfl

@[simp]
theorem whiskerLeft_betti (X : Realization.{u, v, w} R K) (g : Y ⟶ Y') :
    Hom.betti (whiskerLeft X g) = (Hom.betti g).lTensor X.B :=
  rfl

@[simp]
theorem whiskerLeft_deRham (X : Realization.{u, v, w} R K) (g : Y ⟶ Y') :
    Hom.deRham (whiskerLeft X g) = (Hom.deRham g).lTensor X.dR :=
  rfl

/-- Tensoring with an identity on the right is whiskering on the right. -/
theorem tensorHom_id (f : X ⟶ X') (Y : Realization.{u, v, w} R K) :
    tensorHom f (𝟙 Y) = whiskerRight f Y :=
  rfl

/-- Tensoring with an identity on the left is whiskering on the left. -/
theorem id_tensorHom (X : Realization.{u, v, w} R K) (g : Y ⟶ Y') :
    tensorHom (𝟙 X) g = whiskerLeft X g :=
  rfl

/-- The tensor product of two morphisms is the composite of the two whiskerings. -/
theorem tensorHom_def (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom f g = whiskerRight f Y ≫ whiskerLeft X' g :=
  Hom.ext (LinearMap.lTensor_comp_rTensor _ _ _).symm (LinearMap.lTensor_comp_rTensor _ _ _).symm

/-- Whiskering an identity on the right gives the identity. -/
theorem id_whiskerRight (X Y : Realization.{u, v, w} R K) :
    whiskerRight (𝟙 X) Y = 𝟙 (X.tensor Y) :=
  id_tensorHom_id X Y

/-- Whiskering an identity on the left gives the identity. -/
theorem whiskerLeft_id (X Y : Realization.{u, v, w} R K) :
    whiskerLeft X (𝟙 Y) = 𝟙 (X.tensor Y) :=
  id_tensorHom_id X Y

end Functoriality

section LinearEquiv

/-! ### Isomorphisms from linear equivalences -/

variable {X Y : Realization.{u, v, w} R K}

/-- If the Betti and de Rham components of a morphism are linear equivalences, the inverse
equivalences are compatible with the period pairings in the other direction. -/
theorem period_comp_symm (eB : X.B ≃ₗ[R] Y.B) (eD : X.dR ≃ₗ[R] Y.dR)
    (h : ∀ (γ : Dual R Y.B) (ω : X.dR), X.period (γ ∘ₗ eB.toLinearMap) ω = Y.period γ (eD ω))
    (γ : Dual R X.B) (ω : Y.dR) :
    Y.period (γ ∘ₗ eB.symm.toLinearMap) ω = X.period γ (eD.symm ω) := by
  have h' := h (γ ∘ₗ eB.symm.toLinearMap) (eD.symm ω)
  rw [LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id,
    LinearEquiv.apply_symm_apply] at h'
  exact h'.symm

/-- The isomorphism of realizations given by a linear equivalence of the Betti modules and a
linear equivalence of the de Rham modules that respect the period pairings. -/
def isoOfLinearEquiv (eB : X.B ≃ₗ[R] Y.B) (eD : X.dR ≃ₗ[R] Y.dR)
    (h : ∀ (γ : Dual R Y.B) (ω : X.dR), X.period (γ ∘ₗ eB.toLinearMap) ω = Y.period γ (eD ω)) :
    X ≅ Y where
  hom := ⟨eB.toLinearMap, eD.toLinearMap, h⟩
  inv := ⟨eB.symm.toLinearMap, eD.symm.toLinearMap, period_comp_symm eB eD h⟩
  hom_inv_id := Hom.ext (LinearEquiv.symm_comp _) (LinearEquiv.symm_comp _)
  inv_hom_id := Hom.ext (LinearEquiv.comp_symm _) (LinearEquiv.comp_symm _)

variable (eB : X.B ≃ₗ[R] Y.B) (eD : X.dR ≃ₗ[R] Y.dR)
  (h : ∀ (γ : Dual R Y.B) (ω : X.dR), X.period (γ ∘ₗ eB.toLinearMap) ω = Y.period γ (eD ω))

@[simp]
theorem isoOfLinearEquiv_hom_betti :
    Hom.betti (isoOfLinearEquiv eB eD h).hom = eB.toLinearMap :=
  rfl

@[simp]
theorem isoOfLinearEquiv_hom_deRham :
    Hom.deRham (isoOfLinearEquiv eB eD h).hom = eD.toLinearMap :=
  rfl

@[simp]
theorem isoOfLinearEquiv_inv_betti :
    Hom.betti (isoOfLinearEquiv eB eD h).inv = eB.symm.toLinearMap :=
  rfl

@[simp]
theorem isoOfLinearEquiv_inv_deRham :
    Hom.deRham (isoOfLinearEquiv eB eD h).inv = eD.symm.toLinearMap :=
  rfl

end LinearEquiv

section Structure

/-! ### Associator, unitors and braiding -/

/-- The associativity morphism `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` of realizations. -/
def associator (X Y Z : Realization.{u, v, w} R K) :
    (X.tensor Y).tensor Z ⟶ X.tensor (Y.tensor Z) where
  betti := (TensorProduct.assoc R X.B Y.B Z.B).toLinearMap
  deRham := (TensorProduct.assoc R X.dR Y.dR Z.dR).toLinearMap
  period_comp γ ω := by
    have h : ((X.tensor Y).tensor Z).period ∘ₗ
          (TensorProduct.assoc R X.B Y.B Z.B).toLinearMap.dualMap =
        (X.tensor (Y.tensor Z)).period.compl₂
          (TensorProduct.assoc R X.dR Y.dR Z.dR).toLinearMap :=
      dual_tensor_hom_ext_threefold' fun γ₁ γ₂ γ₃ =>
        TensorProduct.ext_threefold fun ω₁ ω₂ ω₃ => by
          rw [LinearMap.comp_apply, LinearMap.dualMap_apply', dualDistrib_comp_assoc,
            LinearMap.compl₂_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
            tensor_period_dualDistrib_tmul, tensor_period_dualDistrib_tmul,
            tensor_period_dualDistrib_tmul, tensor_period_dualDistrib_tmul, mul_assoc]
    exact LinearMap.congr_fun₂ h γ ω

/-- The inverse associativity morphism `X ⊗ (Y ⊗ Z) ⟶ (X ⊗ Y) ⊗ Z` of realizations. -/
def associatorInv (X Y Z : Realization.{u, v, w} R K) :
    X.tensor (Y.tensor Z) ⟶ (X.tensor Y).tensor Z where
  betti := (TensorProduct.assoc R X.B Y.B Z.B).symm.toLinearMap
  deRham := (TensorProduct.assoc R X.dR Y.dR Z.dR).symm.toLinearMap
  period_comp := period_comp_symm (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z))
    (TensorProduct.assoc R X.B Y.B Z.B) (TensorProduct.assoc R X.dR Y.dR Z.dR)
    (Hom.period_comp (associator X Y Z))

/-- The left unit morphism `𝟙 ⊗ X ⟶ X` of realizations. -/
def leftUnitor (X : Realization.{u, v, u} R K) : (tensorUnit R K).tensor X ⟶ X where
  betti := (TensorProduct.lid R X.B).toLinearMap
  deRham := (TensorProduct.lid R X.dR).toLinearMap
  period_comp γ ω := by
    have h : ((tensorUnit R K).tensor X).period (γ ∘ₗ (TensorProduct.lid R X.B).toLinearMap) =
        X.period γ ∘ₗ (TensorProduct.lid R X.dR).toLinearMap := by
      rw [comp_lid_eq_dualDistrib]
      refine TensorProduct.ext' fun r ω₁ => ?_
      rw [tensor_period_dualDistrib_tmul, tensorUnit_period, LinearMap.id_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
        Algebra.smul_def]
    exact LinearMap.congr_fun h ω

/-- The inverse left unit morphism `X ⟶ 𝟙 ⊗ X` of realizations. -/
def leftUnitorInv (X : Realization.{u, v, u} R K) : X ⟶ (tensorUnit R K).tensor X where
  betti := (TensorProduct.lid R X.B).symm.toLinearMap
  deRham := (TensorProduct.lid R X.dR).symm.toLinearMap
  period_comp := period_comp_symm (X := (tensorUnit R K).tensor X) (Y := X)
    (TensorProduct.lid R X.B) (TensorProduct.lid R X.dR) (Hom.period_comp (leftUnitor X))

/-- The right unit morphism `X ⊗ 𝟙 ⟶ X` of realizations. -/
def rightUnitor (X : Realization.{u, v, u} R K) : X.tensor (tensorUnit R K) ⟶ X where
  betti := (TensorProduct.rid R X.B).toLinearMap
  deRham := (TensorProduct.rid R X.dR).toLinearMap
  period_comp γ ω := by
    have h : (X.tensor (tensorUnit R K)).period (γ ∘ₗ (TensorProduct.rid R X.B).toLinearMap) =
        X.period γ ∘ₗ (TensorProduct.rid R X.dR).toLinearMap := by
      rw [comp_rid_eq_dualDistrib]
      refine TensorProduct.ext' fun ω₁ r => ?_
      rw [tensor_period_dualDistrib_tmul, tensorUnit_period, LinearMap.id_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, map_smul,
        Algebra.smul_def, mul_comm]
    exact LinearMap.congr_fun h ω

/-- The inverse right unit morphism `X ⟶ X ⊗ 𝟙` of realizations. -/
def rightUnitorInv (X : Realization.{u, v, u} R K) : X ⟶ X.tensor (tensorUnit R K) where
  betti := (TensorProduct.rid R X.B).symm.toLinearMap
  deRham := (TensorProduct.rid R X.dR).symm.toLinearMap
  period_comp := period_comp_symm (X := X.tensor (tensorUnit R K)) (Y := X)
    (TensorProduct.rid R X.B) (TensorProduct.rid R X.dR) (Hom.period_comp (rightUnitor X))

/-- The symmetry morphism `X ⊗ Y ⟶ Y ⊗ X` of realizations. -/
def braiding (X Y : Realization.{u, v, w} R K) : X.tensor Y ⟶ Y.tensor X where
  betti := (TensorProduct.comm R X.B Y.B).toLinearMap
  deRham := (TensorProduct.comm R X.dR Y.dR).toLinearMap
  period_comp γ ω := by
    have h : (X.tensor Y).period ∘ₗ (TensorProduct.comm R X.B Y.B).toLinearMap.dualMap =
        (Y.tensor X).period.compl₂ (TensorProduct.comm R X.dR Y.dR).toLinearMap :=
      dual_tensor_hom_ext₂ fun γ₁ γ₂ ω₁ ω₂ => by
        rw [LinearMap.comp_apply, LinearMap.dualMap_apply', dualDistrib_comp_comm,
          LinearMap.compl₂_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
          tensor_period_dualDistrib_tmul, tensor_period_dualDistrib_tmul, mul_comm]
    exact LinearMap.congr_fun₂ h γ ω

@[simp]
theorem associator_betti (X Y Z : Realization.{u, v, w} R K) :
    Hom.betti (associator X Y Z) = (TensorProduct.assoc R X.B Y.B Z.B).toLinearMap :=
  rfl

@[simp]
theorem associator_deRham (X Y Z : Realization.{u, v, w} R K) :
    Hom.deRham (associator X Y Z) = (TensorProduct.assoc R X.dR Y.dR Z.dR).toLinearMap :=
  rfl

@[simp]
theorem associatorInv_betti (X Y Z : Realization.{u, v, w} R K) :
    Hom.betti (associatorInv X Y Z) = (TensorProduct.assoc R X.B Y.B Z.B).symm.toLinearMap :=
  rfl

@[simp]
theorem associatorInv_deRham (X Y Z : Realization.{u, v, w} R K) :
    Hom.deRham (associatorInv X Y Z) = (TensorProduct.assoc R X.dR Y.dR Z.dR).symm.toLinearMap :=
  rfl

@[simp]
theorem leftUnitor_betti (X : Realization.{u, v, u} R K) :
    Hom.betti (leftUnitor X) = (TensorProduct.lid R X.B).toLinearMap :=
  rfl

@[simp]
theorem leftUnitor_deRham (X : Realization.{u, v, u} R K) :
    Hom.deRham (leftUnitor X) = (TensorProduct.lid R X.dR).toLinearMap :=
  rfl

@[simp]
theorem leftUnitorInv_betti (X : Realization.{u, v, u} R K) :
    Hom.betti (leftUnitorInv X) = (TensorProduct.lid R X.B).symm.toLinearMap :=
  rfl

@[simp]
theorem leftUnitorInv_deRham (X : Realization.{u, v, u} R K) :
    Hom.deRham (leftUnitorInv X) = (TensorProduct.lid R X.dR).symm.toLinearMap :=
  rfl

@[simp]
theorem rightUnitor_betti (X : Realization.{u, v, u} R K) :
    Hom.betti (rightUnitor X) = (TensorProduct.rid R X.B).toLinearMap :=
  rfl

@[simp]
theorem rightUnitor_deRham (X : Realization.{u, v, u} R K) :
    Hom.deRham (rightUnitor X) = (TensorProduct.rid R X.dR).toLinearMap :=
  rfl

@[simp]
theorem rightUnitorInv_betti (X : Realization.{u, v, u} R K) :
    Hom.betti (rightUnitorInv X) = (TensorProduct.rid R X.B).symm.toLinearMap :=
  rfl

@[simp]
theorem rightUnitorInv_deRham (X : Realization.{u, v, u} R K) :
    Hom.deRham (rightUnitorInv X) = (TensorProduct.rid R X.dR).symm.toLinearMap :=
  rfl

@[simp]
theorem braiding_betti (X Y : Realization.{u, v, w} R K) :
    Hom.betti (braiding X Y) = (TensorProduct.comm R X.B Y.B).toLinearMap :=
  rfl

@[simp]
theorem braiding_deRham (X Y : Realization.{u, v, w} R K) :
    Hom.deRham (braiding X Y) = (TensorProduct.comm R X.dR Y.dR).toLinearMap :=
  rfl

@[simp]
theorem associator_comp_associatorInv (X Y Z : Realization.{u, v, w} R K) :
    associator X Y Z ≫ associatorInv X Y Z = 𝟙 ((X.tensor Y).tensor Z) :=
  Hom.ext (LinearEquiv.symm_comp _) (LinearEquiv.symm_comp _)

@[simp]
theorem associatorInv_comp_associator (X Y Z : Realization.{u, v, w} R K) :
    associatorInv X Y Z ≫ associator X Y Z = 𝟙 (X.tensor (Y.tensor Z)) :=
  Hom.ext (LinearEquiv.comp_symm _) (LinearEquiv.comp_symm _)

@[simp]
theorem leftUnitor_comp_leftUnitorInv (X : Realization.{u, v, u} R K) :
    leftUnitor X ≫ leftUnitorInv X = 𝟙 ((tensorUnit R K).tensor X) :=
  Hom.ext (LinearEquiv.symm_comp _) (LinearEquiv.symm_comp _)

@[simp]
theorem leftUnitorInv_comp_leftUnitor (X : Realization.{u, v, u} R K) :
    leftUnitorInv X ≫ leftUnitor X = 𝟙 X :=
  Hom.ext (LinearEquiv.comp_symm _) (LinearEquiv.comp_symm _)

@[simp]
theorem rightUnitor_comp_rightUnitorInv (X : Realization.{u, v, u} R K) :
    rightUnitor X ≫ rightUnitorInv X = 𝟙 (X.tensor (tensorUnit R K)) :=
  Hom.ext (LinearEquiv.symm_comp _) (LinearEquiv.symm_comp _)

@[simp]
theorem rightUnitorInv_comp_rightUnitor (X : Realization.{u, v, u} R K) :
    rightUnitorInv X ≫ rightUnitor X = 𝟙 X :=
  Hom.ext (LinearEquiv.comp_symm _) (LinearEquiv.comp_symm _)

/-- The symmetry is an involution. -/
@[simp]
theorem braiding_comp_braiding (X Y : Realization.{u, v, w} R K) :
    braiding X Y ≫ braiding Y X = 𝟙 (X.tensor Y) :=
  Hom.ext (TensorProduct.comm_comp_comm R X.B Y.B) (TensorProduct.comm_comp_comm R X.dR Y.dR)

/-- The associativity isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` of realizations. -/
@[simps]
def associatorIso (X Y Z : Realization.{u, v, w} R K) :
    (X.tensor Y).tensor Z ≅ X.tensor (Y.tensor Z) where
  hom := associator X Y Z
  inv := associatorInv X Y Z
  hom_inv_id := associator_comp_associatorInv X Y Z
  inv_hom_id := associatorInv_comp_associator X Y Z

/-- The left unit isomorphism `𝟙 ⊗ X ≅ X` of realizations. -/
@[simps]
def leftUnitorIso (X : Realization.{u, v, u} R K) : (tensorUnit R K).tensor X ≅ X where
  hom := leftUnitor X
  inv := leftUnitorInv X
  hom_inv_id := leftUnitor_comp_leftUnitorInv X
  inv_hom_id := leftUnitorInv_comp_leftUnitor X

/-- The right unit isomorphism `X ⊗ 𝟙 ≅ X` of realizations. -/
@[simps]
def rightUnitorIso (X : Realization.{u, v, u} R K) : X.tensor (tensorUnit R K) ≅ X where
  hom := rightUnitor X
  inv := rightUnitorInv X
  hom_inv_id := rightUnitor_comp_rightUnitorInv X
  inv_hom_id := rightUnitorInv_comp_rightUnitor X

/-- The symmetry isomorphism `X ⊗ Y ≅ Y ⊗ X` of realizations. -/
@[simps]
def braidingIso (X Y : Realization.{u, v, w} R K) : X.tensor Y ≅ Y.tensor X where
  hom := braiding X Y
  inv := braiding Y X
  hom_inv_id := braiding_comp_braiding X Y
  inv_hom_id := braiding_comp_braiding Y X

end Structure

section FormalPeriods

/-! ### Relations between formal periods of tensor products

Each morphism above moves from the functional to the form in a formal period (`pm_comp`) or in a
formal de Rham period (`pdr_comp`). The resulting relations are stated for the functionals
`γ ⊠ γ'` and the pure tensors `ω ⊗ ω'`. -/

variable {X X' Y Y' : Realization.{u, v, w} R K}

/-- A pair of morphisms can be moved from the cycles to the forms in a formal period of a tensor
product: `[X ⊗ Y, (γ ∘ f) ⊠ (γ' ∘ g), ω ⊗ ω']^𝔪 = [X' ⊗ Y', γ ⊠ γ', f ω ⊗ g ω']^𝔪`. -/
theorem pm_tensor_comp (f : X ⟶ X') (g : Y ⟶ Y') (γ : Dual R X'.B) (γ' : Dual R Y'.B)
    (ω : X.dR) (ω' : Y.dR) :
    pm (X.tensor Y) (dualDistrib R X.B Y.B ((γ ∘ₗ Hom.betti f) ⊗ₜ[R] (γ' ∘ₗ Hom.betti g)))
        (ω ⊗ₜ[R] ω') =
      pm (X'.tensor Y') (dualDistrib R X'.B Y'.B (γ ⊗ₜ[R] γ'))
        (Hom.deRham f ω ⊗ₜ[R] Hom.deRham g ω') := by
  have h := pm_comp (tensorHom f g) (dualDistrib R X'.B Y'.B (γ ⊗ₜ[R] γ')) (ω ⊗ₜ[R] ω')
  rwa [tensorHom_betti, dualDistrib_comp_map, tensorHom_deRham, TensorProduct.map_tmul] at h

/-- The formal periods of `X ⊗ Y` and of `Y ⊗ X` agree:
`[X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪 = [Y ⊗ X, γ' ⊠ γ, ω' ⊗ ω]^𝔪`. -/
theorem pm_tensor_comm (X Y : Realization.{u, v, w} R K) (γ : Dual R X.B) (γ' : Dual R Y.B)
    (ω : X.dR) (ω' : Y.dR) :
    pm (X.tensor Y) (dualDistrib R X.B Y.B (γ ⊗ₜ[R] γ')) (ω ⊗ₜ[R] ω') =
      pm (Y.tensor X) (dualDistrib R Y.B X.B (γ' ⊗ₜ[R] γ)) (ω' ⊗ₜ[R] ω) := by
  have h := pm_comp (braiding X Y) (dualDistrib R Y.B X.B (γ' ⊗ₜ[R] γ)) (ω ⊗ₜ[R] ω')
  rwa [braiding_betti, dualDistrib_comp_comm, braiding_deRham, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul] at h

/-- The formal periods of `(X ⊗ Y) ⊗ Z` and of `X ⊗ (Y ⊗ Z)` agree. -/
theorem pm_tensor_assoc (X Y Z : Realization.{u, v, w} R K) (γ : Dual R X.B) (γ' : Dual R Y.B)
    (γ'' : Dual R Z.B) (ω : X.dR) (ω' : Y.dR) (ω'' : Z.dR) :
    pm ((X.tensor Y).tensor Z)
        (dualDistrib R (X.B ⊗[R] Y.B) Z.B (dualDistrib R X.B Y.B (γ ⊗ₜ[R] γ') ⊗ₜ[R] γ''))
        ((ω ⊗ₜ[R] ω') ⊗ₜ[R] ω'') =
      pm (X.tensor (Y.tensor Z))
        (dualDistrib R X.B (Y.B ⊗[R] Z.B) (γ ⊗ₜ[R] dualDistrib R Y.B Z.B (γ' ⊗ₜ[R] γ'')))
        (ω ⊗ₜ[R] (ω' ⊗ₜ[R] ω'')) := by
  have h := pm_comp (associator X Y Z)
    (dualDistrib R X.B (Y.B ⊗[R] Z.B) (γ ⊗ₜ[R] dualDistrib R Y.B Z.B (γ' ⊗ₜ[R] γ'')))
    ((ω ⊗ₜ[R] ω') ⊗ₜ[R] ω'')
  rwa [associator_betti, dualDistrib_comp_assoc, associator_deRham, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul] at h

/-- Tensoring with the unit realization on the left does not change a formal period:
`[𝟙 ⊗ X, id ⊠ γ, 1 ⊗ ω]^𝔪 = [X, γ, ω]^𝔪`. -/
theorem pm_tensorUnit_tensor (X : Realization.{u, v, u} R K) (γ : Dual R X.B) (ω : X.dR) :
    pm ((tensorUnit R K).tensor X) (dualDistrib R R X.B ((LinearMap.id : R →ₗ[R] R) ⊗ₜ[R] γ))
        ((1 : R) ⊗ₜ[R] ω) = pm X γ ω := by
  have h := pm_comp (leftUnitor X) γ ((1 : R) ⊗ₜ[R] ω)
  rwa [leftUnitor_betti, comp_lid_eq_dualDistrib, leftUnitor_deRham, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, one_smul] at h

/-- Tensoring with the unit realization on the right does not change a formal period:
`[X ⊗ 𝟙, γ ⊠ id, ω ⊗ 1]^𝔪 = [X, γ, ω]^𝔪`. -/
theorem pm_tensor_tensorUnit (X : Realization.{u, v, u} R K) (γ : Dual R X.B) (ω : X.dR) :
    pm (X.tensor (tensorUnit R K)) (dualDistrib R X.B R (γ ⊗ₜ[R] (LinearMap.id : R →ₗ[R] R)))
        (ω ⊗ₜ[R] (1 : R)) = pm X γ ω := by
  have h := pm_comp (rightUnitor X) γ (ω ⊗ₜ[R] (1 : R))
  rwa [rightUnitor_betti, comp_rid_eq_dualDistrib, rightUnitor_deRham, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, one_smul] at h

/-- A pair of morphisms can be moved from the functionals to the forms in a formal de Rham
period of a tensor product:
`[X ⊗ Y, (η ∘ f) ⊠ (η' ∘ g), ω ⊗ ω']^𝔡𝔯 = [X' ⊗ Y', η ⊠ η', f ω ⊗ g ω']^𝔡𝔯`. -/
theorem pdr_tensor_comp (f : X ⟶ X') (g : Y ⟶ Y') (η : Dual R X'.dR) (η' : Dual R Y'.dR)
    (ω : X.dR) (ω' : Y.dR) :
    pdr (X.tensor Y)
        (dualDistrib R X.dR Y.dR ((η ∘ₗ Hom.deRham f) ⊗ₜ[R] (η' ∘ₗ Hom.deRham g)))
        (ω ⊗ₜ[R] ω') =
      pdr (X'.tensor Y') (dualDistrib R X'.dR Y'.dR (η ⊗ₜ[R] η'))
        (Hom.deRham f ω ⊗ₜ[R] Hom.deRham g ω') := by
  have h := pdr_comp (tensorHom f g) (dualDistrib R X'.dR Y'.dR (η ⊗ₜ[R] η')) (ω ⊗ₜ[R] ω')
  rwa [tensorHom_deRham, dualDistrib_comp_map, TensorProduct.map_tmul] at h

/-- The formal de Rham periods of `X ⊗ Y` and of `Y ⊗ X` agree:
`[X ⊗ Y, η ⊠ η', ω ⊗ ω']^𝔡𝔯 = [Y ⊗ X, η' ⊠ η, ω' ⊗ ω]^𝔡𝔯`. -/
theorem pdr_tensor_comm (X Y : Realization.{u, v, w} R K) (η : Dual R X.dR) (η' : Dual R Y.dR)
    (ω : X.dR) (ω' : Y.dR) :
    pdr (X.tensor Y) (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η')) (ω ⊗ₜ[R] ω') =
      pdr (Y.tensor X) (dualDistrib R Y.dR X.dR (η' ⊗ₜ[R] η)) (ω' ⊗ₜ[R] ω) := by
  have h := pdr_comp (braiding X Y) (dualDistrib R Y.dR X.dR (η' ⊗ₜ[R] η)) (ω ⊗ₜ[R] ω')
  rwa [braiding_deRham, dualDistrib_comp_comm, LinearEquiv.coe_coe, TensorProduct.comm_tmul]
    at h

/-- The formal de Rham periods of `(X ⊗ Y) ⊗ Z` and of `X ⊗ (Y ⊗ Z)` agree. -/
theorem pdr_tensor_assoc (X Y Z : Realization.{u, v, w} R K) (η : Dual R X.dR)
    (η' : Dual R Y.dR) (η'' : Dual R Z.dR) (ω : X.dR) (ω' : Y.dR) (ω'' : Z.dR) :
    pdr ((X.tensor Y).tensor Z)
        (dualDistrib R (X.dR ⊗[R] Y.dR) Z.dR (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η') ⊗ₜ[R] η''))
        ((ω ⊗ₜ[R] ω') ⊗ₜ[R] ω'') =
      pdr (X.tensor (Y.tensor Z))
        (dualDistrib R X.dR (Y.dR ⊗[R] Z.dR) (η ⊗ₜ[R] dualDistrib R Y.dR Z.dR (η' ⊗ₜ[R] η'')))
        (ω ⊗ₜ[R] (ω' ⊗ₜ[R] ω'')) := by
  have h := pdr_comp (associator X Y Z)
    (dualDistrib R X.dR (Y.dR ⊗[R] Z.dR) (η ⊗ₜ[R] dualDistrib R Y.dR Z.dR (η' ⊗ₜ[R] η'')))
    ((ω ⊗ₜ[R] ω') ⊗ₜ[R] ω'')
  rwa [associator_deRham, dualDistrib_comp_assoc, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul] at h

/-- Tensoring with the unit realization on the left does not change a formal de Rham period:
`[𝟙 ⊗ X, id ⊠ η, 1 ⊗ ω]^𝔡𝔯 = [X, η, ω]^𝔡𝔯`. -/
theorem pdr_tensorUnit_tensor (X : Realization.{u, v, u} R K) (η : Dual R X.dR) (ω : X.dR) :
    pdr ((tensorUnit R K).tensor X)
        (dualDistrib R R X.dR ((LinearMap.id : R →ₗ[R] R) ⊗ₜ[R] η)) ((1 : R) ⊗ₜ[R] ω) =
      pdr X η ω := by
  have h := pdr_comp (leftUnitor X) η ((1 : R) ⊗ₜ[R] ω)
  rwa [leftUnitor_deRham, comp_lid_eq_dualDistrib, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    one_smul] at h

/-- Tensoring with the unit realization on the right does not change a formal de Rham period:
`[X ⊗ 𝟙, η ⊠ id, ω ⊗ 1]^𝔡𝔯 = [X, η, ω]^𝔡𝔯`. -/
theorem pdr_tensor_tensorUnit (X : Realization.{u, v, u} R K) (η : Dual R X.dR) (ω : X.dR) :
    pdr (X.tensor (tensorUnit R K))
        (dualDistrib R X.dR R (η ⊗ₜ[R] (LinearMap.id : R →ₗ[R] R))) (ω ⊗ₜ[R] (1 : R)) =
      pdr X η ω := by
  have h := pdr_comp (rightUnitor X) η (ω ⊗ₜ[R] (1 : R))
  rwa [rightUnitor_deRham, comp_rid_eq_dualDistrib, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
    one_smul] at h

end FormalPeriods

end Realization

end MotivicCoaction
