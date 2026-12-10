/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Tensor.Inverse

/-!
# The antipode is multiplicative and involutive for braided fibres

For a commutative Hopf algebra the antipode is a homomorphism of algebras. Here this is derived
for the antipode `S : MatrixCoeff G F → MatrixCoeff F G` between two fibres with braided tensor
structures and duals, by a trick that needs no computation.

The algebra `A = MatrixCoeff F G` is commutative. The identity of `A` is the period map of a
comparison from `F` to `G` with values in `A` itself, the tautological comparison, and it is
monoidal because the identity is a homomorphism of algebras. Its inverse
(`MotivicCoaction.Comparison.inv`) is a monoidal comparison from `G` to `F` with values in `A`
(`MotivicCoaction.Comparison.isMonoidal_inv`), and its period map is `id ∘ S = S`. The period map
of a monoidal comparison is multiplicative, so `S` is.

The same trick gives `S ∘ S = id`. The inverse of the inverse of a monoidal comparison is the
comparison itself (`MotivicCoaction.Comparison.inv_inv`), and for the tautological comparison the
period map of the double inverse is `S ∘ S`. For a commutative Hopf algebra both facts are
classical; Mathlib's versions live in a module that is not compiled here.

A direct proof would need an arrow between `(X ⊗ Y)^∨` and `X^∨ ⊗ Y^∨`, which a quiver with duals
does not have. The monoidality of the inverse comparison was proved instead from the uniqueness of
inverse matrices, and the braiding enters through the commutativity of `A`.

## Main definitions

* `MotivicCoaction.MatrixCoeff.antipodeAlgHom`: the antipode as a homomorphism of algebras.

## Main statements

* `MotivicCoaction.MatrixCoeff.antipode_mul`: `S (a * b) = S a * S b`.
* `MotivicCoaction.MatrixCoeff.antipode_pow`: `S (a ^ n) = (S a) ^ n`.
* `MotivicCoaction.MatrixCoeff.antipode_comp_antipode`: `S ∘ S = id`.
-/

@[expose] public section

open scoped TensorProduct

namespace MotivicCoaction

open TensorQuiver DualQuiver

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

namespace MatrixCoeff

variable [BraidedTensorQuiver C] [DualQuiver C] (F G : Fibre R C) [F.Tensor] [G.Tensor]
  [F.Braided] [G.Braided] [F.Dual] [G.Dual]

/-- The tautological comparison from `F` to `G` with values in the commutative algebra
`MatrixCoeff F G`: its period map is the identity. It is monoidal. -/
noncomputable def tautological : Comparison F G (MatrixCoeff F G) :=
  Comparison.ofLinear (AlgHom.id R (MatrixCoeff F G)).toLinearMap

instance isMonoidal_tautological : (tautological F G).IsMonoidal :=
  Comparison.isMonoidal_ofLinear _

/-- The period map of the inverse of the tautological comparison is the antipode. -/
theorem per_inv_tautological : (tautological F G).inv.per = antipode G F := by
  rw [Comparison.per_inv, tautological, Comparison.per_ofLinear]
  rfl

/-- **The antipode is multiplicative** for fibres with braided tensor structures and duals:
`S (a * b) = S a * S b` for `S : MatrixCoeff G F → MatrixCoeff F G`. -/
theorem antipode_mul (a b : MatrixCoeff G F) :
    antipode G F (a * b) = antipode G F a * antipode G F b := by
  have h := Comparison.per_mul (tautological F G).inv a b
  rwa [per_inv_tautological] at h

/-- **The antipode as a homomorphism of algebras** `MatrixCoeff G F →ₐ[R] MatrixCoeff F G`, for
fibres with braided tensor structures and duals. For `F = G` this is the statement that the
antipode of the commutative Hopf algebra `MatrixCoeff F F` is a homomorphism of algebras. -/
noncomputable def antipodeAlgHom : MatrixCoeff G F →ₐ[R] MatrixCoeff F G :=
  AlgHom.ofLinearMap (antipode G F) (antipode_one G F) (antipode_mul F G)

@[simp]
theorem antipodeAlgHom_apply (a : MatrixCoeff G F) : antipodeAlgHom F G a = antipode G F a :=
  rfl

theorem antipode_pow (a : MatrixCoeff G F) (n : ℕ) :
    antipode G F (a ^ n) = antipode G F a ^ n :=
  map_pow (antipodeAlgHom F G) a n

/-- **The antipode is an involution** for fibres with braided tensor structures and duals:
`S_{G,F} ∘ S_{F,G} = id` on `MatrixCoeff F G`. -/
theorem antipode_comp_antipode : antipode G F ∘ₗ antipode F G = LinearMap.id := by
  have h := congrArg Comparison.per (Comparison.inv_inv (tautological F G))
  rw [Comparison.per_inv, Comparison.per_inv, tautological, Comparison.per_ofLinear] at h
  simpa [LinearMap.comp_assoc] using h

@[simp]
theorem antipode_antipode (a : MatrixCoeff F G) : antipode G F (antipode F G a) = a :=
  LinearMap.congr_fun (antipode_comp_antipode F G) a

/-- The antipode of the commutative Hopf algebra `MatrixCoeff F F` is multiplicative. -/
theorem hopfAntipode_mul (a b : MatrixCoeff F F) :
    HopfAlgebraStruct.antipode R (a * b) =
      HopfAlgebraStruct.antipode R a * HopfAlgebraStruct.antipode R b :=
  antipode_mul F F a b

/-- The antipode of the commutative Hopf algebra `MatrixCoeff F F` is an involution. -/
theorem hopfAntipode_antipode (a : MatrixCoeff F F) :
    HopfAlgebraStruct.antipode R (HopfAlgebraStruct.antipode R a) = a :=
  antipode_antipode F F a

end MatrixCoeff

end MotivicCoaction
