/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Tensor.Basic
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The ring of formal matrix coefficients

Let `F`, `G` be fibres with tensor structures on a tensor quiver `C`. The product constructed in
`MotivicCoaction.Tensor.Basic`,

`[X, γ, v] * [Y, γ', v'] = [X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')]`,

makes `MatrixCoeff F G` an `R`-algebra, with unit the generator `1 = [𝟙, ε_F⁻¹, ε_G 1]`. It is
commutative when `C` has braiding arrows and the tensor structures of `F` and `G` are braided.
For `F = ω_B` and `G = ω_dR` this is the ring structure of motivic periods `𝒫^𝔪`, and for
`F = G = ω_dR` that of de Rham periods `𝒫^𝔡𝔯`.

Each axiom is the relation attached to one coherence arrow of the quiver:

* associativity comes from the associator `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`,
* the unit laws come from the unitors `𝟙 ⊗ X ⟶ X` and `X ⊗ 𝟙 ⟶ X`,
* commutativity comes from the braiding `X ⊗ Y ⟶ Y ⊗ X`.

The three proofs have the same shape. Take associativity. The two triple products of generators are
generators at the vertices `(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)`, with vectors `μ (μ (v ⊗ v') ⊗ v'')` and
`μ (v ⊗ μ (v' ⊗ v''))`. The second vector is the image of the first under `G α`, where `α` is the
associator arrow, so the relation `[X, γ ∘ F f, v] = [Y, γ, G f v]` moves `α` to the functional. It
remains to compare two functionals on `F ((X ⊗ Y) ⊗ Z)`, and both take the value
`γ x * γ' y * γ'' z` on `μ (μ (x ⊗ y) ⊗ z)`. Such elements span, because the maps `μ` are
surjective.

## Main definitions

* `MotivicCoaction.MatrixCoeff.instRing`: the ring structure on `MatrixCoeff F G`.
* `MotivicCoaction.MatrixCoeff.instAlgebra`: its structure of `R`-algebra.
* `MotivicCoaction.MatrixCoeff.instCommRing`: commutativity, for braided tensor structures.

## Main statements

* `MotivicCoaction.MatrixCoeff.mk_mul_mk`: the product of two generators.
* `MotivicCoaction.MatrixCoeff.one_def`: the unit is the generator `[𝟙, ε_F⁻¹, ε_G 1]`.
* `MotivicCoaction.MatrixCoeff.algebraMap_eq_mk`: the scalar `r` is the generator
  `[𝟙, ε_F⁻¹, ε_G r]`.
* `MotivicCoaction.MatrixCoeff.map_mul_of_mk`: a linear map out of `MatrixCoeff F G` is
  multiplicative as soon as it is multiplicative on generators.

## Implementation notes

The ring structure extends the existing additive group structure of `MatrixCoeff F G`, and the
algebra structure is built with `Algebra.ofModule` from the existing module structure. So the
module structure underlying the algebra is the old one by definition, and tensor products such as
`MatrixCoeff F G ⊗[R] MatrixCoeff G H` formed before and after this file are the same type with
the same structure.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

open TensorQuiver

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

namespace MatrixCoeff

open Fibre.Tensor

section Ring

variable [TensorQuiver C] {F G : Fibre R C} [F.Tensor] [G.Tensor]

/-- Associativity of the product on generators. This is the relation attached to the associator
arrow `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`. -/
theorem mulₗ_assoc_mk {X Y Z : C} (γ : Dual R (F.obj X)) (v : G.obj X) (γ' : Dual R (F.obj Y))
    (v' : G.obj Y) (γ'' : Dual R (F.obj Z)) (v'' : G.obj Z) :
    mulₗ F G (mulₗ F G (mk F G X γ v) (mk F G Y γ' v')) (mk F G Z γ'' v'') =
      mulₗ F G (mk F G X γ v) (mulₗ F G (mk F G Y γ' v') (mk F G Z γ'' v'')) := by
  rw [mulₗ_mk_mk, mulₗ_mk_mk, mulₗ_mk_mk, mulₗ_mk_mk, ← map_associator G X Y Z v v' v'',
    ← mk_comp]
  congr 1
  exact linearMap_ext₃ F fun x y z => by simp [mul_assoc]

/-- The product of formal matrix coefficients is associative. After the instance `instRing` this
is `mul_assoc`. -/
theorem mulₗ_assoc (a b c : MatrixCoeff F G) :
    mulₗ F G (mulₗ F G a b) c = mulₗ F G a (mulₗ F G b c) := by
  induction a using induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | mk X γ v =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | mk Y γ' v' =>
      induction c using induction_on with
      | zero => simp
      | add c c' hc hc' => simp only [map_add, hc, hc']
      | mk Z γ'' v'' => exact mulₗ_assoc_mk γ v γ' v' γ'' v''

/-- The generator `[𝟙, ε_F⁻¹, ε_G 1]` is a left unit on generators. This is the relation attached
to the left unitor arrow `𝟙 ⊗ X ⟶ X`. -/
theorem mulₗ_unit_mk {X : C} (γ : Dual R (F.obj X)) (v : G.obj X) :
    mulₗ F G (mk F G (unit C) (ε F).symm.toLinearMap (ε G 1)) (mk F G X γ v) = mk F G X γ v := by
  rw [mulₗ_mk_mk]
  conv_rhs => rw [← one_smul R v, ← map_leftUnitor G X 1 v, ← mk_comp]
  congr 1
  exact linearMap_ext_unit_left F fun x => by simp

/-- The generator `[𝟙, ε_F⁻¹, ε_G 1]` is a right unit on generators. This is the relation attached
to the right unitor arrow `X ⊗ 𝟙 ⟶ X`. -/
theorem mulₗ_mk_unit {X : C} (γ : Dual R (F.obj X)) (v : G.obj X) :
    mulₗ F G (mk F G X γ v) (mk F G (unit C) (ε F).symm.toLinearMap (ε G 1)) = mk F G X γ v := by
  rw [mulₗ_mk_mk]
  conv_rhs => rw [← one_smul R v, ← map_rightUnitor G X v 1, ← mk_comp]
  congr 1
  exact linearMap_ext_unit_right F fun x => by simp

/-- **The ring of formal matrix coefficients** between two fibres with tensor structures. The
product of generators is `[X, γ, v] * [Y, γ', v'] = [X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')]` and the
unit is `[𝟙, ε_F⁻¹, ε_G 1]`. For `F = ω_B` and `G = ω_dR` this is the ring of motivic periods. -/
noncomputable instance instRing : Ring (MatrixCoeff F G) where
  __ := instAddCommGroup F G
  mul a b := mulₗ F G a b
  one := mk F G (unit C) (ε F).symm.toLinearMap (ε G 1)
  left_distrib a b c := map_add (mulₗ F G a) b c
  right_distrib a b c := LinearMap.map_add₂ (mulₗ F G) a b c
  zero_mul a := LinearMap.map_zero₂ (mulₗ F G) a
  mul_zero a := map_zero (mulₗ F G a)
  mul_assoc := mulₗ_assoc
  one_mul a := by
    change mulₗ F G (mk F G (unit C) (ε F).symm.toLinearMap (ε G 1)) a = a
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, ha, ha']
    | mk X γ v => exact mulₗ_unit_mk γ v
  mul_one a := by
    change mulₗ F G a (mk F G (unit C) (ε F).symm.toLinearMap (ε G 1)) = a
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
    | mk X γ v => exact mulₗ_mk_unit γ v

theorem mul_def (a b : MatrixCoeff F G) : a * b = mulₗ F G a b :=
  rfl

variable (F G) in
/-- **The unit of the ring of formal matrix coefficients** is the generator `[𝟙, ε_F⁻¹, ε_G 1]` of
the unit vertex. -/
theorem one_def : (1 : MatrixCoeff F G) = mk F G (unit C) (ε F).symm.toLinearMap (ε G 1) :=
  rfl

/-- **The product of two generators**:
`[X, γ, v] * [Y, γ', v'] = [X ⊗ Y, (γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')]`, where `γ ⊠ γ'` is the
functional `x ⊗ y ↦ γ x * γ' y`. -/
theorem mk_mul_mk {X Y : C} (γ : Dual R (F.obj X)) (v : G.obj X) (γ' : Dual R (F.obj Y))
    (v' : G.obj Y) :
    mk F G X γ v * mk F G Y γ' v' =
      mk F G (tensorObj X Y)
        (TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] γ') ∘ₗ (μ F X Y).symm.toLinearMap)
        (μ G X Y (v ⊗ₜ[R] v')) :=
  mulₗ_mk_mk γ v γ' v'

theorem of_mul_of {X Y : C} (s : Dual R (F.obj X) ⊗[R] G.obj X)
    (t : Dual R (F.obj Y) ⊗[R] G.obj Y) :
    of F G X s * of F G Y t = mulOf F G X Y (s ⊗ₜ[R] t) :=
  mulₗ_of_of s t

/-- A linear map from formal matrix coefficients to a ring, not necessarily associative or
unital, is multiplicative as soon as it is multiplicative on generators. -/
theorem map_mul_of_mk {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    (φ : MatrixCoeff F G →ₗ[R] A)
    (h : ∀ (X Y : C) (γ : Dual R (F.obj X)) (v : G.obj X) (γ' : Dual R (F.obj Y))
      (v' : G.obj Y),
      φ (mk F G X γ v * mk F G Y γ' v') = φ (mk F G X γ v) * φ (mk F G Y γ' v'))
    (a b : MatrixCoeff F G) : φ (a * b) = φ a * φ b := by
  induction a using induction_on with
  | zero => simp
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]
  | mk X γ v =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add, mul_add]
    | mk Y γ' v' => exact h X Y γ v γ' v'

/-- **The algebra of formal matrix coefficients.** Its module structure is the existing one of
`MatrixCoeff F G`, by definition. -/
noncomputable instance instAlgebra : Algebra R (MatrixCoeff F G) :=
  Algebra.ofModule (fun r a b => LinearMap.map_smul₂ (mulₗ F G) r a b)
    fun r a b => map_smul (mulₗ F G a) r b

/-- The scalar `r` of the algebra of formal matrix coefficients is the generator `[𝟙, ε_F⁻¹, ε_G r]`
of the unit vertex. -/
theorem algebraMap_eq_mk (r : R) :
    algebraMap R (MatrixCoeff F G) r = mk F G (unit C) (ε F).symm.toLinearMap (ε G r) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← mk_smul_right, ← map_smul, smul_eq_mul, mul_one]

variable (F G) in
/-- The module structure underlying the algebra of formal matrix coefficients is the module
structure of `MotivicCoaction.MatrixCoeff`, by definition. -/
theorem algebra_toModule :
    (Algebra.toModule : Module R (MatrixCoeff F G)) = instModule F G :=
  rfl

variable (F G) in
/-- The bilinear map `mulₗ` is the multiplication of the algebra of formal matrix coefficients. -/
theorem mulₗ_eq_mul : mulₗ F G = LinearMap.mul R (MatrixCoeff F G) :=
  rfl

/-- Two homomorphisms of algebras out of the formal matrix coefficients are equal if they agree
on the generators `[X, γ, v]`. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A] {φ ψ : MatrixCoeff F G →ₐ[R] A}
    (h : ∀ (X : C) (γ : Dual R (F.obj X)) (v : G.obj X),
      φ (mk F G X γ v) = ψ (mk F G X γ v)) : φ = ψ :=
  AlgHom.toLinearMap_injective (hom_ext h)

end Ring

section CommRing

variable [BraidedTensorQuiver C] {F G : Fibre R C} [F.Tensor] [G.Tensor] [F.Braided] [G.Braided]

/-- Commutativity of the product on generators. This is the relation attached to the braiding arrow
`X ⊗ Y ⟶ Y ⊗ X`. -/
theorem mk_mul_mk_comm {X Y : C} (γ : Dual R (F.obj X)) (v : G.obj X) (γ' : Dual R (F.obj Y))
    (v' : G.obj Y) :
    mk F G X γ v * mk F G Y γ' v' = mk F G Y γ' v' * mk F G X γ v := by
  rw [mk_mul_mk, mk_mul_mk, ← Fibre.Braided.map_braiding G X Y v v', ← mk_comp]
  congr 1
  exact linearMap_ext F fun x y => by simp [mul_comm]

/-- **The commutative ring of formal matrix coefficients** between two fibres with braided tensor
structures on a braided tensor quiver. This is the case of motivic periods, where the fibres are
symmetric monoidal functors on a Tannakian category. -/
noncomputable instance instCommRing : CommRing (MatrixCoeff F G) where
  __ := instRing
  mul_comm a b := by
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, mul_add, ha, ha']
    | mk X γ v =>
      induction b using induction_on with
      | zero => simp
      | add b b' hb hb' => rw [add_mul, mul_add, hb, hb']
      | mk Y γ' v' => exact mk_mul_mk_comm γ v γ' v'

end CommRing

end MatrixCoeff

end MotivicCoaction
