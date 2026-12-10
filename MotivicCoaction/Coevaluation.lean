/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The coevaluation element of a finite free module

For a finite free module `V` over a commutative ring `R`, the element

`coev R V = ∑ i, b i ⊗ b.coord i  :  V ⊗[R] Module.Dual R V`

does not depend on the basis `b`. It is the copy of the identity of `V` inside `V ⊗ V*`, and it is
what gets inserted "in the middle" of a matrix coefficient to produce a coaction.

Mathlib has `coevaluation K V` over a field `K`. Here the base is any commutative ring and the
module is finite free, and the statement we need most is not basis independence itself but the
slightly stronger *dinaturality*: for a linear map `f : V → W`,

`∑ i, f (b i) ⊗ b.coord i = ∑ j, c j ⊗ (c.coord j ∘ f)`   in `W ⊗[R] Module.Dual R V`.

Basis independence is the case `f = id`. Dinaturality is exactly what makes the coaction on formal
matrix coefficients compatible with the relations coming from morphisms.

## Main statements

* `MotivicCoaction.sum_map_tmul_coord`: dinaturality, for arbitrary finite bases.
* `MotivicCoaction.coev`: the coevaluation element.
* `MotivicCoaction.coev_eq_sum`: its expression in any finite basis.
* `MotivicCoaction.rTensor_coev`: dinaturality stated with `LinearMap.dualMap`.
* `MotivicCoaction.sum_coord_smul_tmul`, `MotivicCoaction.sum_tmul_coord_smul`: the two triangle
  identities in the form used later.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

variable {R : Type*} [CommRing R]
variable {V : Type*} [AddCommGroup V] [Module R V]
variable {W : Type*} [AddCommGroup W] [Module R W]

/-- **Dinaturality of the coevaluation.** For finite bases `b` of `V` and `c` of `W` and a linear
map `f : V → W`, the elements `∑ i, f (b i) ⊗ b i*` and `∑ j, c j ⊗ (c j* ∘ f)` of `W ⊗ V*` agree.
Both are the image of `f` under `Hom(V, W) ≅ W ⊗ V*`. -/
theorem sum_map_tmul_coord {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Basis ι R V) (c : Basis κ R W) (f : V →ₗ[R] W) :
    ∑ i, f (b i) ⊗ₜ[R] b.coord i = ∑ j, c j ⊗ₜ[R] (c.coord j ∘ₗ f) := by
  classical
  have h1 : ∀ i, f (b i) = ∑ j, c.coord j (f (b i)) • c j := fun i => by
    simp [Basis.coord_apply, Basis.sum_repr]
  have h2 : ∀ j, c.coord j ∘ₗ f = ∑ i, c.coord j (f (b i)) • b.coord i := fun j =>
    (b.sum_dual_apply_smul_coord (c.coord j ∘ₗ f)).symm
  calc ∑ i, f (b i) ⊗ₜ[R] b.coord i
      = ∑ i, ∑ j, c.coord j (f (b i)) • (c j ⊗ₜ[R] b.coord i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, ← h1 i]
    _ = ∑ j, ∑ i, c.coord j (f (b i)) • (c j ⊗ₜ[R] b.coord i) := Finset.sum_comm
    _ = ∑ j, c j ⊗ₜ[R] (c.coord j ∘ₗ f) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, ← h2 j]

/-- A functional is recovered from its values on a finite basis, after tensoring on the right:
`∑ i, (γ (b i) • b i*) ⊗ v = γ ⊗ v`. -/
theorem sum_coord_smul_tmul {ι : Type*} [Fintype ι] (b : Basis ι R V) (γ : Dual R V) (w : W) :
    ∑ i, (γ (b i) • b.coord i) ⊗ₜ[R] w = γ ⊗ₜ[R] w := by
  classical
  rw [← TensorProduct.sum_tmul, b.sum_dual_apply_smul_coord γ]

/-- A vector is recovered from its coordinates in a finite basis, after tensoring on the left:
`∑ i, w ⊗ (b i* v • b i) = w ⊗ v`. -/
theorem sum_tmul_coord_smul {ι : Type*} [Fintype ι] (b : Basis ι R V) (w : W) (v : V) :
    ∑ i, w ⊗ₜ[R] (b.coord i v • b i) = w ⊗ₜ[R] v := by
  rw [← TensorProduct.tmul_sum]
  congr 1
  simp [Basis.coord_apply, Basis.sum_repr]

section Coev

variable (R V)
variable [Module.Free R V] [Module.Finite R V]

/-- The coevaluation element `∑ i, b i ⊗ b i*` of `V ⊗ V*`, for a finite free module `V`. It is
defined with the basis chosen by `Module.Free.chooseBasis`; `coev_eq_sum` shows that any finite
basis gives the same element. -/
noncomputable def coev : V ⊗[R] Dual R V :=
  ∑ i, Free.chooseBasis R V i ⊗ₜ[R] (Free.chooseBasis R V).coord i

variable {R V}

/-- The coevaluation element in an arbitrary finite basis. -/
theorem coev_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι R V) :
    coev R V = ∑ i, b i ⊗ₜ[R] b.coord i := by
  simpa [coev] using sum_map_tmul_coord (Free.chooseBasis R V) b LinearMap.id

/-- Dinaturality of the coevaluation element: pushing it forward along `f` in the first factor is
the same as pulling it back along `f` in the second. -/
theorem rTensor_coev [Module.Free R W] [Module.Finite R W] (f : V →ₗ[R] W) :
    f.rTensor (Dual R V) (coev R V) = f.dualMap.lTensor W (coev R W) := by
  simp only [coev, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  exact sum_map_tmul_coord _ _ f

end Coev

end MotivicCoaction
