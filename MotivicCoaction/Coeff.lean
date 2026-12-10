/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Coevaluation
public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Matrix coefficients of a single object

Fix a commutative ring `R`. For `R`-modules `W` and `V`, an element `γ ⊗ v` of
`Module.Dual R W ⊗[R] V` is a *matrix coefficient*: think of `W` and `V` as two realizations of one
object (Betti and de Rham, say), of `γ` as a cycle and of `v` as a differential form.

For a third module `U` that is finite free there is a comultiplication "through `U`",

`comul U : W* ⊗ V → (W* ⊗ U) ⊗ (U* ⊗ V)`,   `γ ⊗ v ↦ ∑ i, (γ ⊗ uᵢ) ⊗ (uᵢ* ⊗ v)`,

which inserts the coevaluation element of `U` in the middle, and there is the evaluation
`eval : V* ⊗ V → R`. This file proves that these satisfy coassociativity and the two counit
identities, in the generality of four (respectively two) different modules. Taking all modules
equal gives the coalgebra `End(V)* = V* ⊗ V` of matrix coefficients of `V`.

The same computations, carried out for a whole family of objects related by morphisms, give the
formal period spaces in `MotivicCoaction.MatrixCoeff`.

## Main definitions and statements

* `MotivicCoaction.Coeff.eval`: evaluation `γ ⊗ v ↦ γ v`.
* `MotivicCoaction.Coeff.comul`: the comultiplication through a finite free module.
* `MotivicCoaction.Coeff.comul_tmul`: its value on a pure tensor, in any finite basis.
* `MotivicCoaction.Coeff.comul_coassoc`: coassociativity.
* `MotivicCoaction.Coeff.rTensor_eval_comp_comul`, `MotivicCoaction.Coeff.lTensor_eval_comp_comul`:
  the counit identities.
* `MotivicCoaction.Coeff.coalgebra`: the coalgebra structure on `V* ⊗ V`.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

section TensorScalars

variable {S : Type*} [CommSemiring S] {M : Type*} [AddCommMonoid M] [Module S M]

/-- A scalar in the left factor `S` of `S ⊗ M` can be moved to the right factor. -/
theorem tmul_eq_one_tmul_smul (r : S) (x : M) : r ⊗ₜ[S] x = (1 : S) ⊗ₜ[S] (r • x) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A scalar in the right factor `S` of `M ⊗ S` can be moved to the left factor. -/
theorem tmul_eq_smul_tmul_one (x : M) (r : S) : x ⊗ₜ[S] r = (r • x) ⊗ₜ[S] (1 : S) := by
  rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

end TensorScalars

variable {R : Type*} [CommRing R]

variable {W : Type*} [AddCommGroup W] [Module R W]
variable {V : Type*} [AddCommGroup V] [Module R V]

namespace Coeff

/-- Evaluation of a functional on a vector, `γ ⊗ v ↦ γ v`. This is the counit of the coalgebra of
matrix coefficients. -/
def eval : Dual R V ⊗[R] V →ₗ[R] R :=
  TensorProduct.lift LinearMap.id

@[simp]
theorem eval_tmul (γ : Dual R V) (v : V) : eval (γ ⊗ₜ[R] v) = γ v := by
  simp [eval]

section Comul

variable (U : Type*) [AddCommGroup U] [Module R U] [Module.Free R U] [Module.Finite R U]

/-- The comultiplication through a finite free module `U`: it sends `γ ⊗ v` to
`∑ i, (γ ⊗ uᵢ) ⊗ (uᵢ* ⊗ v)` for any basis `(uᵢ)` of `U`. It is defined without a basis, by
inserting the coevaluation element of `U` and rearranging the four tensor factors. -/
noncomputable def comul : Dual R W ⊗[R] V →ₗ[R] (Dual R W ⊗[R] U) ⊗[R] (Dual R U ⊗[R] V) :=
  TensorProduct.map LinearMap.id (TensorProduct.comm R V (Dual R U)).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (Dual R W) V U (Dual R U)).toLinearMap ∘ₗ
      (TensorProduct.mk R (Dual R W ⊗[R] V) (U ⊗[R] Dual R U)).flip (coev R U)

variable {U}

/-- The comultiplication on a pure tensor, in an arbitrary finite basis of the middle module. -/
theorem comul_tmul {ι : Type*} [Fintype ι] (b : Basis ι R U) (γ : Dual R W) (v : V) :
    comul U (γ ⊗ₜ[R] v) = ∑ i, (γ ⊗ₜ[R] b i) ⊗ₜ[R] (b.coord i ⊗ₜ[R] v) := by
  simp [comul, coev_eq_sum b, map_sum]

end Comul

section Laws

variable (U₁ : Type*) [AddCommGroup U₁] [Module R U₁] [Module.Free R U₁] [Module.Finite R U₁]
variable (U₂ : Type*) [AddCommGroup U₂] [Module R U₂] [Module.Free R U₂] [Module.Finite R U₂]

/-- **Coassociativity** of the comultiplication, for four modules `W, U₁, U₂, V`: splitting first
through `U₂` and then through `U₁` agrees with splitting first through `U₁` and then through
`U₂`. -/
theorem comul_coassoc :
    (TensorProduct.assoc R (Dual R W ⊗[R] U₁) (Dual R U₁ ⊗[R] U₂)
        (Dual R U₂ ⊗[R] V)).toLinearMap ∘ₗ
        (comul (W := W) (V := U₂) U₁).rTensor (Dual R U₂ ⊗[R] V) ∘ₗ comul (W := W) (V := V) U₂ =
      (comul (W := U₁) (V := V) U₂).lTensor (Dual R W ⊗[R] U₁) ∘ₗ comul (W := W) (V := V) U₁ := by
  refine TensorProduct.ext' fun γ v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    comul_tmul (Free.chooseBasis R U₁), comul_tmul (Free.chooseBasis R U₂), map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

end Laws

/-- **Left counit identity.** Splitting through `W` itself and evaluating the left factor does
nothing. -/
theorem rTensor_eval_comp_comul [Module.Free R W] [Module.Finite R W] :
    (eval (V := W)).rTensor (Dual R W ⊗[R] V) ∘ₗ comul (W := W) (V := V) W =
      TensorProduct.mk R R (Dual R W ⊗[R] V) 1 := by
  refine TensorProduct.ext' fun γ v => ?_
  simp only [LinearMap.comp_apply, comul_tmul (Free.chooseBasis R W), map_sum,
    LinearMap.rTensor_tmul, eval_tmul, TensorProduct.mk_apply]
  calc ∑ i, γ (Free.chooseBasis R W i) ⊗ₜ[R] ((Free.chooseBasis R W).coord i ⊗ₜ[R] v)
      = ∑ i, (1 : R) ⊗ₜ[R]
          ((γ (Free.chooseBasis R W i) • (Free.chooseBasis R W).coord i) ⊗ₜ[R] v) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tmul_eq_one_tmul_smul, TensorProduct.smul_tmul']
    _ = (1 : R) ⊗ₜ[R] (γ ⊗ₜ[R] v) := by
        rw [← TensorProduct.tmul_sum, sum_coord_smul_tmul]

/-- **Right counit identity.** Splitting through `V` itself and evaluating the right factor does
nothing. -/
theorem lTensor_eval_comp_comul [Module.Free R V] [Module.Finite R V] :
    (eval (V := V)).lTensor (Dual R W ⊗[R] V) ∘ₗ comul (W := W) (V := V) V =
      (TensorProduct.mk R (Dual R W ⊗[R] V) R).flip 1 := by
  refine TensorProduct.ext' fun γ v => ?_
  simp only [LinearMap.comp_apply, comul_tmul (Free.chooseBasis R V), map_sum,
    LinearMap.lTensor_tmul, eval_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  calc ∑ i, (γ ⊗ₜ[R] Free.chooseBasis R V i) ⊗ₜ[R] (Free.chooseBasis R V).coord i v
      = ∑ i, (γ ⊗ₜ[R] ((Free.chooseBasis R V).coord i v • Free.chooseBasis R V i)) ⊗ₜ[R]
          (1 : R) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tmul_eq_smul_tmul_one, TensorProduct.tmul_smul]
    _ = (γ ⊗ₜ[R] v) ⊗ₜ[R] (1 : R) := by
        rw [← TensorProduct.sum_tmul, sum_tmul_coord_smul]

/-- The coalgebra `End(V)* = V* ⊗ V` of matrix coefficients of a finite free module `V`, with
comultiplication `γ ⊗ v ↦ ∑ i, (γ ⊗ eᵢ) ⊗ (eᵢ* ⊗ v)` and counit `γ ⊗ v ↦ γ v`. It is stated as a
definition, not a global instance, so that it cannot clash with other coalgebra structures on
tensor products. -/
@[instance_reducible]
noncomputable def coalgebra (V : Type*) [AddCommGroup V] [Module R V] [Module.Free R V]
    [Module.Finite R V] : Coalgebra R (Dual R V ⊗[R] V) where
  comul := comul V
  counit := eval
  coassoc := comul_coassoc V V
  rTensor_counit_comp_comul := rTensor_eval_comp_comul
  lTensor_counit_comp_comul := lTensor_eval_comp_comul

end Coeff

end MotivicCoaction
