/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization.TensorHom

/-!
# Tensor products of matrix realizations

For matrices `P : m → n → K` and `Q : m' → n' → K`, the tensor product of the matrix realizations
`ofMatrix R P` and `ofMatrix R Q` is isomorphic to the matrix realization of the Kronecker
product of `P` and `Q`, the matrix with rows indexed by `m × m'`, columns indexed by `n × n'`,
and entries `P i j * Q i' j'`. The isomorphism identifies `(m → R) ⊗ (m' → R)` with `m × m' → R`
on the Betti side and `(n → R) ⊗ (n' → R)` with `n × n' → R` on the de Rham side.

Consequently every formal period of the tensor product of two matrix realizations, taken along
a product of coordinate functionals and a tensor product of standard basis vectors, is a formal
period of a single matrix realization, to which the formulas of `MotivicCoaction.Realization`
for the period map and the coaction apply.

## Main definitions

* `MotivicCoaction.Realization.piTensorEquiv`: the linear equivalence
  `(m → R) ⊗ (m' → R) ≃ (m × m' → R)`.
* `MotivicCoaction.Realization.tensorOfMatrixIso`: the isomorphism between the tensor product of
  two matrix realizations and the matrix realization of the Kronecker product.

## Main statements

* `MotivicCoaction.Realization.pm_tensor_ofMatrix`,
  `MotivicCoaction.Realization.pdr_tensor_ofMatrix`: the formal periods of a tensor product of
  matrix realizations are formal periods of the Kronecker product.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory TensorProduct

namespace MotivicCoaction

namespace Realization

universe u v w'

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

variable {m n m' n' : Type w'}

variable (R) in
/-- The identification of `(m → R) ⊗ (m' → R)` with `m × m' → R`, which sends `x ⊗ y` to the
function `(i, i') ↦ x i * y i'`. -/
noncomputable def piTensorEquiv (m m' : Type w') [Finite m] [Finite m'] :
    (m → R) ⊗[R] (m' → R) ≃ₗ[R] (m × m' → R) :=
  ((Pi.basisFun R m).tensorProduct (Pi.basisFun R m')).equivFun

@[simp]
theorem piTensorEquiv_tmul_apply [Finite m] [Finite m'] (x : m → R) (y : m' → R) (i : m)
    (i' : m') : piTensorEquiv R m m' (x ⊗ₜ[R] y) (i, i') = x i * y i' := by
  simp [piTensorEquiv, Basis.equivFun_apply, mul_comm]

/-- The tensor product of two standard basis vectors corresponds to a standard basis vector. -/
theorem piTensorEquiv_single_tmul_single [Finite m] [Finite m'] [DecidableEq m]
    [DecidableEq m'] (i : m) (i' : m') :
    piTensorEquiv R m m' (Pi.single i 1 ⊗ₜ[R] Pi.single i' 1) = Pi.single (i, i') 1 := by
  ext ⟨k, k'⟩
  by_cases hk : k = i <;> by_cases hk' : k' = i' <;> simp [hk, hk']

/-- The coordinate functional at `(i, i')` corresponds to the product of the coordinate
functionals at `i` and at `i'`. -/
theorem proj_comp_piTensorEquiv [Finite m] [Finite m'] (i : m) (i' : m') :
    (LinearMap.proj (i, i') : (m × m' → R) →ₗ[R] R) ∘ₗ (piTensorEquiv R m m').toLinearMap =
      dualDistrib R (m → R) (m' → R) (LinearMap.proj i ⊗ₜ[R] LinearMap.proj i') :=
  TensorProduct.ext' fun x y => by simp

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']

variable (R) in
/-- **The tensor product of two matrix realizations is the matrix realization of the Kronecker
product** of the two period matrices, whose entry at `((i, i'), (j, j'))` is
`P i j * Q i' j'`. -/
noncomputable def tensorOfMatrixIso (P : m → n → K) (Q : m' → n' → K) :
    (ofMatrix R P).tensor (ofMatrix R Q) ≅
      ofMatrix R (fun (a : m × m') (b : n × n') => P a.1 b.1 * Q a.2 b.2) :=
  isoOfLinearEquiv (piTensorEquiv R m m') (piTensorEquiv R n n') fun γ ω => by
    have h : ((ofMatrix R P).tensor (ofMatrix R Q)).period ∘ₗ
          (piTensorEquiv R m m').toLinearMap.dualMap =
        (matrixPairing R (fun (a : m × m') (b : n × n') => P a.1 b.1 * Q a.2 b.2)).compl₂
          (piTensorEquiv R n n').toLinearMap := by
      refine (Pi.basisFun R (m × m')).dualBasis.ext fun k => ?_
      refine ((Pi.basisFun R n).tensorProduct (Pi.basisFun R n')).ext fun l => ?_
      obtain ⟨i, i'⟩ := k
      obtain ⟨j, j'⟩ := l
      have hk : (Pi.basisFun R (m × m')).dualBasis (i, i') = LinearMap.proj (i, i') := by
        rw [Basis.coe_dualBasis, basisFun_coord]
      rw [hk, LinearMap.comp_apply, LinearMap.dualMap_apply', proj_comp_piTensorEquiv,
        Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply, tensor_ofMatrix_period,
        LinearMap.compl₂_apply, LinearEquiv.coe_coe, piTensorEquiv_single_tmul_single,
        matrixPairing_proj_single]
    exact LinearMap.congr_fun₂ h γ ω

@[simp]
theorem tensorOfMatrixIso_hom_betti (P : m → n → K) (Q : m' → n' → K) :
    Hom.betti (tensorOfMatrixIso R P Q).hom = (piTensorEquiv R m m').toLinearMap :=
  rfl

@[simp]
theorem tensorOfMatrixIso_hom_deRham (P : m → n → K) (Q : m' → n' → K) :
    Hom.deRham (tensorOfMatrixIso R P Q).hom = (piTensorEquiv R n n').toLinearMap :=
  rfl

@[simp]
theorem tensorOfMatrixIso_inv_betti (P : m → n → K) (Q : m' → n' → K) :
    Hom.betti (tensorOfMatrixIso R P Q).inv = (piTensorEquiv R m m').symm.toLinearMap :=
  rfl

@[simp]
theorem tensorOfMatrixIso_inv_deRham (P : m → n → K) (Q : m' → n' → K) :
    Hom.deRham (tensorOfMatrixIso R P Q).inv = (piTensorEquiv R n n').symm.toLinearMap :=
  rfl

/-- The formal periods of a tensor product of two matrix realizations are formal periods of the
matrix realization of the Kronecker product: the formal period along the cycle `γᵢ ⊠ γᵢ'` and
the form `ωⱼ ⊗ ωⱼ'` is the formal period of the Kronecker product along the cycle with index
`(i, i')` and the form with index `(j, j')`. -/
theorem pm_tensor_ofMatrix (P : m → n → K) (Q : m' → n' → K) (i : m) (i' : m') (j : n)
    (j' : n') :
    pm ((ofMatrix R P).tensor (ofMatrix R Q))
        (dualDistrib R (m → R) (m' → R) (LinearMap.proj i ⊗ₜ[R] LinearMap.proj i'))
        (Pi.single j 1 ⊗ₜ[R] Pi.single j' 1) =
      pm (ofMatrix R (fun (a : m × m') (b : n × n') => P a.1 b.1 * Q a.2 b.2))
        (LinearMap.proj (i, i')) (Pi.single (j, j') 1) := by
  have h := pm_comp (tensorOfMatrixIso R P Q).hom (LinearMap.proj (i, i'))
    (Pi.single j 1 ⊗ₜ[R] Pi.single j' 1)
  rwa [tensorOfMatrixIso_hom_betti, proj_comp_piTensorEquiv, tensorOfMatrixIso_hom_deRham,
    LinearEquiv.coe_coe, piTensorEquiv_single_tmul_single] at h

/-- The formal de Rham periods of a tensor product of two matrix realizations are formal de Rham
periods of the matrix realization of the Kronecker product. -/
theorem pdr_tensor_ofMatrix (P : m → n → K) (Q : m' → n' → K) (j : n) (j' : n') (k : n)
    (k' : n') :
    pdr ((ofMatrix R P).tensor (ofMatrix R Q))
        (dualDistrib R (n → R) (n' → R) (LinearMap.proj j ⊗ₜ[R] LinearMap.proj j'))
        (Pi.single k 1 ⊗ₜ[R] Pi.single k' 1) =
      pdr (ofMatrix R (fun (a : m × m') (b : n × n') => P a.1 b.1 * Q a.2 b.2))
        (LinearMap.proj (j, j')) (Pi.single (k, k') 1) := by
  have h := pdr_comp (tensorOfMatrixIso R P Q).hom (LinearMap.proj (j, j'))
    (Pi.single k 1 ⊗ₜ[R] Pi.single k' 1)
  rwa [tensorOfMatrixIso_hom_deRham, proj_comp_piTensorEquiv, LinearEquiv.coe_coe,
    piTensorEquiv_single_tmul_single] at h

end Realization

end MotivicCoaction
