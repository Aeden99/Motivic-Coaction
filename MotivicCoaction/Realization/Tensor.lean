/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Realization
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The tensor product of Betti–de Rham realizations

Let `K` be a commutative `R`-algebra. For two realizations `X` and `Y` over `R` with periods in
`K` (see `MotivicCoaction.Realization`), the tensor product `X ⊗ Y` has Betti module
`X.B ⊗ Y.B`, de Rham module `X.dR ⊗ Y.dR`, and the period pairing determined by

`⟨γ ⊠ γ', ω ⊗ ω'⟩ = ⟨γ, ω⟩ * ⟨γ', ω'⟩`.

Here `γ ⊠ γ'` is the functional `x ⊗ y ↦ γ x * γ' y` on `X.B ⊗ Y.B`, which Mathlib calls
`TensorProduct.dualDistrib R X.B Y.B (γ ⊗ₜ γ')`. The Betti modules are finite free, so every
functional on `X.B ⊗ Y.B` is a sum of such products (`TensorProduct.dualDistribEquiv`), and the
formula does determine the pairing. In bases, the period matrix of `X ⊗ Y` is the Kronecker
product of the period matrices of `X` and `Y`.

The geometric model is the Künneth formula: on a product of two varieties, the integral of
`ω ∧ ω'` over a product cycle `γ × γ'` is the product of the integral of `ω` over `γ` and the
integral of `ω'` over `γ'`. None of that geometry is formalized here.

The unit for this tensor product is the realization with both modules equal to `R` and the
pairing `⟨γ, r⟩ = γ r`, viewed in `K`. Its modules live in the universe of `R`, so it is an object
of `Realization.{u, v, u} R K`.

This file contains the two objects and the formulas for their periods. The morphisms between
tensor products (functoriality, associativity, units, symmetry) are in
`MotivicCoaction.Realization.TensorHom`.

## Main definitions

* `MotivicCoaction.Realization.tensorPairing`: the tensor product of two pairings
  `M* × V → K` and `N* × W → K`, for finite projective `M` and `N`.
* `MotivicCoaction.Realization.tensor`: the tensor product of two realizations.
* `MotivicCoaction.Realization.tensorUnit`: the unit realization.

## Main statements

* `MotivicCoaction.Realization.dual_tensor_hom_ext`,
  `MotivicCoaction.Realization.dual_tensor_hom_ext₂`: linear and bilinear maps out of the dual of
  `M ⊗ N` are determined by their values on the functionals `γ ⊠ γ'`.
* `MotivicCoaction.Realization.tensor_period_dualDistrib_tmul`: periods of a tensor product are
  products of periods.
* `MotivicCoaction.Realization.tensor_period_coord_tensorProduct`: the period matrix of a tensor
  product is the Kronecker product of the period matrices, in arbitrary bases.
* `MotivicCoaction.Realization.tensor_ofMatrix_period`: the same for matrix realizations.
* `MotivicCoaction.Realization.per_pm_tensor`: the period map is multiplicative on the formal
  periods of a tensor product.
* `MotivicCoaction.Realization.coaction_pm_tensor`,
  `MotivicCoaction.Realization.comul_pdr_tensor`,
  `MotivicCoaction.Realization.counit_pdr_tensor`: the coaction, the comultiplication and the
  counit on the formal periods of a tensor product.
-/

@[expose] public section

open scoped TensorProduct

open Module TensorProduct

namespace MotivicCoaction

namespace Realization

universe u v w w'

section DualDistrib

/-! ### Products of functionals

For functionals `γ` on `M` and `γ'` on `N`, the functional `γ ⊠ γ'` on `M ⊗ N` sends `x ⊗ y` to
`γ x * γ' y`. In Mathlib it is `TensorProduct.dualDistrib R M N (γ ⊗ₜ γ')`. The lemmas of this
section say how these products behave under the structure maps of the tensor product, and that
they span the dual of `M ⊗ N` when `M` and `N` are finite projective. -/

variable {R : Type*} [CommRing R]
variable {M N P M' N' Q : Type*}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M']
variable [AddCommGroup N'] [Module R N'] [AddCommGroup Q] [Module R Q]

/-- The product of functionals is natural in both modules:
`(γ ⊠ γ') ∘ (f ⊗ g) = (γ ∘ f) ⊠ (γ' ∘ g)`. -/
theorem dualDistrib_comp_map (γ : Dual R M') (γ' : Dual R N') (f : M →ₗ[R] M')
    (g : N →ₗ[R] N') :
    dualDistrib R M' N' (γ ⊗ₜ[R] γ') ∘ₗ TensorProduct.map f g =
      dualDistrib R M N ((γ ∘ₗ f) ⊗ₜ[R] (γ' ∘ₗ g)) :=
  TensorProduct.ext' fun x y => by simp

/-- The product of functionals is compatible with the associativity isomorphism
`(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)`: `(γ ⊠ (γ' ⊠ γ'')) ∘ assoc = (γ ⊠ γ') ⊠ γ''`. -/
theorem dualDistrib_comp_assoc (γ : Dual R M) (γ' : Dual R N) (γ'' : Dual R P) :
    dualDistrib R M (N ⊗[R] P) (γ ⊗ₜ[R] dualDistrib R N P (γ' ⊗ₜ[R] γ'')) ∘ₗ
        (TensorProduct.assoc R M N P).toLinearMap =
      dualDistrib R (M ⊗[R] N) P (dualDistrib R M N (γ ⊗ₜ[R] γ') ⊗ₜ[R] γ'') :=
  TensorProduct.ext_threefold fun x y z => by simp [mul_assoc]

/-- The product of functionals is compatible with the inverse of the associativity isomorphism:
`((γ ⊠ γ') ⊠ γ'') ∘ assoc⁻¹ = γ ⊠ (γ' ⊠ γ'')`. -/
theorem dualDistrib_comp_assoc_symm (γ : Dual R M) (γ' : Dual R N) (γ'' : Dual R P) :
    dualDistrib R (M ⊗[R] N) P (dualDistrib R M N (γ ⊗ₜ[R] γ') ⊗ₜ[R] γ'') ∘ₗ
        (TensorProduct.assoc R M N P).symm.toLinearMap =
      dualDistrib R M (N ⊗[R] P) (γ ⊗ₜ[R] dualDistrib R N P (γ' ⊗ₜ[R] γ'')) := by
  rw [← dualDistrib_comp_assoc, LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]

/-- The product of functionals is compatible with the symmetry `M ⊗ N ≅ N ⊗ M`:
`(γ' ⊠ γ) ∘ comm = γ ⊠ γ'`. -/
theorem dualDistrib_comp_comm (γ : Dual R M) (γ' : Dual R N) :
    dualDistrib R N M (γ' ⊗ₜ[R] γ) ∘ₗ (TensorProduct.comm R M N).toLinearMap =
      dualDistrib R M N (γ ⊗ₜ[R] γ') :=
  TensorProduct.ext' fun x y => by simp [mul_comm]

/-- Under `R ⊗ M ≅ M`, a functional `γ` on `M` corresponds to the product of the identity
functional of `R` with `γ`. -/
theorem comp_lid_eq_dualDistrib (γ : Dual R M) :
    γ ∘ₗ (TensorProduct.lid R M).toLinearMap =
      dualDistrib R R M ((LinearMap.id : R →ₗ[R] R) ⊗ₜ[R] γ) :=
  TensorProduct.ext' fun r x => by simp

/-- Under `M ⊗ R ≅ M`, a functional `γ` on `M` corresponds to the product of `γ` with the
identity functional of `R`. -/
theorem comp_rid_eq_dualDistrib (γ : Dual R M) :
    γ ∘ₗ (TensorProduct.rid R M).toLinearMap =
      dualDistrib R M R (γ ⊗ₜ[R] (LinearMap.id : R →ₗ[R] R)) :=
  TensorProduct.ext' fun x r => by simp [mul_comm]

/-- The coordinate functionals of the tensor product of two bases are the products of the
coordinate functionals. -/
theorem coord_tensorProduct {ι κ : Type*} (b : Basis ι R M) (c : Basis κ R N) (i : ι) (j : κ) :
    (b.tensorProduct c).coord (i, j) = dualDistrib R M N (b.coord i ⊗ₜ[R] c.coord j) :=
  TensorProduct.ext' fun x y => by simp [Basis.coord_apply, mul_comm]

section Ext

variable [Module.Finite R M] [Module.Projective R M] [Module.Finite R N] [Module.Projective R N]

/-- For finite projective modules `M` and `N`, every functional on `M ⊗ N` is a sum of products
`γ ⊠ γ'`. Hence two linear maps out of the dual of `M ⊗ N` that agree on these products are
equal. -/
theorem dual_tensor_hom_ext {φ ψ : Dual R (M ⊗[R] N) →ₗ[R] Q}
    (h : ∀ (γ : Dual R M) (γ' : Dual R N),
      φ (dualDistrib R M N (γ ⊗ₜ[R] γ')) = ψ (dualDistrib R M N (γ ⊗ₜ[R] γ'))) : φ = ψ := by
  have h' : φ ∘ₗ dualDistrib R M N = ψ ∘ₗ dualDistrib R M N := TensorProduct.ext' h
  refine LinearMap.ext fun δ => ?_
  obtain ⟨t, rfl⟩ := (dualDistribEquiv R M N).surjective δ
  have ht : dualDistribEquiv R M N t = dualDistrib R M N t :=
    LinearMap.congr_fun toLinearMap_dualDistribEquiv t
  rw [ht]
  exact LinearMap.congr_fun h' t

/-- **Extensionality for pairings on a tensor product.** For finite projective modules `M` and
`N`, two bilinear maps on `(M ⊗ N)* × (M' ⊗ N')` that agree on all pairs
`(γ ⊠ γ', x ⊗ y)` are equal. -/
theorem dual_tensor_hom_ext₂ {φ ψ : Dual R (M ⊗[R] N) →ₗ[R] M' ⊗[R] N' →ₗ[R] Q}
    (h : ∀ (γ : Dual R M) (γ' : Dual R N) (x : M') (y : N'),
      φ (dualDistrib R M N (γ ⊗ₜ[R] γ')) (x ⊗ₜ[R] y) =
        ψ (dualDistrib R M N (γ ⊗ₜ[R] γ')) (x ⊗ₜ[R] y)) : φ = ψ :=
  dual_tensor_hom_ext fun γ γ' => TensorProduct.ext' (h γ γ')

end Ext

section ExtThreefold

variable [Module.Finite R M] [Module.Free R M] [Module.Finite R N] [Module.Free R N]
variable [Module.Finite R P] [Module.Free R P]

/-- Two linear maps out of the dual of `(M ⊗ N) ⊗ P` that agree on all products
`(γ ⊠ γ') ⊠ γ''` are equal, for finite free modules. -/
theorem dual_tensor_hom_ext_threefold {φ ψ : Dual R ((M ⊗[R] N) ⊗[R] P) →ₗ[R] Q}
    (h : ∀ (γ : Dual R M) (γ' : Dual R N) (γ'' : Dual R P),
      φ (dualDistrib R (M ⊗[R] N) P (dualDistrib R M N (γ ⊗ₜ[R] γ') ⊗ₜ[R] γ'')) =
        ψ (dualDistrib R (M ⊗[R] N) P (dualDistrib R M N (γ ⊗ₜ[R] γ') ⊗ₜ[R] γ''))) :
    φ = ψ :=
  dual_tensor_hom_ext fun δ γ'' => LinearMap.congr_fun (dual_tensor_hom_ext
    (φ := φ ∘ₗ dualDistrib R (M ⊗[R] N) P ∘ₗ
      (TensorProduct.mk R (Dual R (M ⊗[R] N)) (Dual R P)).flip γ'')
    (ψ := ψ ∘ₗ dualDistrib R (M ⊗[R] N) P ∘ₗ
      (TensorProduct.mk R (Dual R (M ⊗[R] N)) (Dual R P)).flip γ'')
    fun γ γ' => h γ γ' γ'') δ

/-- Two linear maps out of the dual of `M ⊗ (N ⊗ P)` that agree on all products
`γ ⊠ (γ' ⊠ γ'')` are equal, for finite free modules. -/
theorem dual_tensor_hom_ext_threefold' {φ ψ : Dual R (M ⊗[R] (N ⊗[R] P)) →ₗ[R] Q}
    (h : ∀ (γ : Dual R M) (γ' : Dual R N) (γ'' : Dual R P),
      φ (dualDistrib R M (N ⊗[R] P) (γ ⊗ₜ[R] dualDistrib R N P (γ' ⊗ₜ[R] γ''))) =
        ψ (dualDistrib R M (N ⊗[R] P) (γ ⊗ₜ[R] dualDistrib R N P (γ' ⊗ₜ[R] γ'')))) :
    φ = ψ :=
  dual_tensor_hom_ext fun γ δ => LinearMap.congr_fun (dual_tensor_hom_ext
    (φ := φ ∘ₗ dualDistrib R M (N ⊗[R] P) ∘ₗ
      TensorProduct.mk R (Dual R M) (Dual R (N ⊗[R] P)) γ)
    (ψ := ψ ∘ₗ dualDistrib R M (N ⊗[R] P) ∘ₗ
      TensorProduct.mk R (Dual R M) (Dual R (N ⊗[R] P)) γ)
    fun γ' γ'' => h γ γ' γ'') δ

end ExtThreefold

end DualDistrib

section TensorPairing

/-! ### The tensor product of two pairings -/

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]
variable {M N V W : Type*}
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
variable [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The tensor product of two pairings with values in a commutative algebra `K`. For pairings
`p : M* × V → K` and `q : N* × W → K` with `M` and `N` finite projective, it is the pairing
`(M ⊗ N)* × (V ⊗ W) → K` determined by `⟨γ ⊠ γ', v ⊗ w⟩ = ⟨γ, v⟩ * ⟨γ', w⟩`. It is obtained from
the map `(M* ⊗ N*) ⊗ (V ⊗ W) ≅ (M* ⊗ V) ⊗ (N* ⊗ W) → K ⊗ K → K` through the isomorphism
`M* ⊗ N* ≅ (M ⊗ N)*`. -/
noncomputable def tensorPairing (p : Dual R M →ₗ[R] V →ₗ[R] K) (q : Dual R N →ₗ[R] W →ₗ[R] K) :
    Dual R (M ⊗[R] N) →ₗ[R] V ⊗[R] W →ₗ[R] K :=
  TensorProduct.curry
      (LinearMap.mul' R K ∘ₗ TensorProduct.map (TensorProduct.lift p) (TensorProduct.lift q) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R (Dual R M) (Dual R N) V W).toLinearMap) ∘ₗ
    (dualDistribEquiv R M N).symm.toLinearMap

/-- The defining formula of the tensor product of two pairings:
`⟨γ ⊠ γ', v ⊗ w⟩ = ⟨γ, v⟩ * ⟨γ', w⟩`. -/
@[simp]
theorem tensorPairing_dualDistrib_tmul (p : Dual R M →ₗ[R] V →ₗ[R] K)
    (q : Dual R N →ₗ[R] W →ₗ[R] K) (γ : Dual R M) (γ' : Dual R N) (v : V) (w : W) :
    tensorPairing p q (dualDistrib R M N (γ ⊗ₜ[R] γ')) (v ⊗ₜ[R] w) = p γ v * q γ' w := by
  have h : (dualDistribEquiv R M N).symm (dualDistrib R M N (γ ⊗ₜ[R] γ')) = γ ⊗ₜ[R] γ' := by
    rw [← toLinearMap_dualDistribEquiv]
    exact LinearEquiv.symm_apply_apply _ _
  simp [tensorPairing, h]

end TensorPairing

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

section Objects

/-! ### The tensor product and the unit -/

/-- The tensor product of two realizations: the Betti and de Rham modules are the tensor products
of the Betti and de Rham modules, and the period pairing is the product of the period pairings,
`⟨γ ⊠ γ', ω ⊗ ω'⟩ = ⟨γ, ω⟩ * ⟨γ', ω'⟩`. In bases, the period matrix is the Kronecker product of
the two period matrices. -/
noncomputable abbrev tensor (X Y : Realization.{u, v, w} R K) : Realization.{u, v, w} R K where
  B := X.B ⊗[R] Y.B
  dR := X.dR ⊗[R] Y.dR
  period := tensorPairing X.period Y.period

variable (R K) in
/-- The pairing of the unit realization: `⟨γ, r⟩ = γ r`, viewed in `K`. -/
noncomputable def unitPairing : Dual R R →ₗ[R] R →ₗ[R] K :=
  (LinearMap.id : Dual R R →ₗ[R] R →ₗ[R] R).compr₂ (Algebra.linearMap R K)

@[simp]
theorem unitPairing_apply (γ : Dual R R) (r : R) :
    unitPairing R K γ r = algebraMap R K (γ r) :=
  rfl

variable (R K) in
/-- The unit realization: both modules are `R`, and the period pairing is evaluation,
`⟨γ, r⟩ = γ r` viewed in `K`. Its period along the identity functional and the vector `1` is
`1`. -/
noncomputable abbrev tensorUnit : Realization.{u, v, u} R K where
  B := R
  dR := R
  period := unitPairing R K

end Objects

section Periods

/-! ### Period formulas -/

/-- **Periods of a tensor product are products of periods**:
`⟨γ ⊠ γ', ω ⊗ ω'⟩ = ⟨γ, ω⟩ * ⟨γ', ω'⟩`. Since the functionals `γ ⊠ γ'` span the dual of the Betti
module of the tensor product, this determines its period pairing. -/
theorem tensor_period_dualDistrib_tmul (X Y : Realization.{u, v, w} R K) (γ : Dual R X.B)
    (γ' : Dual R Y.B) (ω : X.dR) (ω' : Y.dR) :
    (X.tensor Y).period (dualDistrib R X.B Y.B (γ ⊗ₜ[R] γ')) (ω ⊗ₜ[R] ω') =
      X.period γ ω * Y.period γ' ω' :=
  tensorPairing_dualDistrib_tmul X.period Y.period γ γ' ω ω'

/-- The period pairing of the unit realization is evaluation, viewed in `K`. -/
theorem tensorUnit_period (γ : Dual R R) (r : R) :
    (tensorUnit R K).period γ r = algebraMap R K (γ r) :=
  rfl

/-- The period of the unit realization along the identity functional and the vector `1` is
`1`. -/
theorem tensorUnit_period_id_one :
    (tensorUnit R K).period (LinearMap.id : R →ₗ[R] R) 1 = 1 := by
  simp

/-- The period of the formal period `[𝟙, id, 1]^𝔪` of the unit realization is `1`. -/
theorem per_pm_tensorUnit :
    per R K (pm (tensorUnit R K) (LinearMap.id : R →ₗ[R] R) 1) = 1 := by
  simp

/-- The period map is multiplicative on the formal periods of a tensor product:
`per [X ⊗ Y, γ ⊠ γ', ω ⊗ ω']^𝔪 = per [X, γ, ω]^𝔪 * per [Y, γ', ω']^𝔪`. -/
theorem per_pm_tensor (X Y : Realization.{u, v, w} R K) (γ : Dual R X.B) (γ' : Dual R Y.B)
    (ω : X.dR) (ω' : Y.dR) :
    per R K (pm (X.tensor Y) (dualDistrib R X.B Y.B (γ ⊗ₜ[R] γ')) (ω ⊗ₜ[R] ω')) =
      per R K (pm X γ ω) * per R K (pm Y γ' ω') := by
  simp

/-- **The period matrix of a tensor product is the Kronecker product of the period matrices**,
in arbitrary bases: for bases `b`, `c` of the Betti modules and `d`, `e` of the de Rham modules,
the period of the tensor product along the `(i, i')`-th coordinate functional of the basis
`b ⊗ c` and the `(j, j')`-th vector of the basis `d ⊗ e` is the product of the corresponding
periods of the two factors. -/
theorem tensor_period_coord_tensorProduct (X Y : Realization.{u, v, w} R K)
    {ι ι' κ κ' : Type*} (b : Basis ι R X.B) (c : Basis ι' R Y.B) (d : Basis κ R X.dR)
    (e : Basis κ' R Y.dR) (i : ι) (i' : ι') (j : κ) (j' : κ') :
    (X.tensor Y).period ((b.tensorProduct c).coord (i, i')) ((d.tensorProduct e) (j, j')) =
      X.period (b.coord i) (d j) * Y.period (c.coord i') (e j') := by
  rw [coord_tensorProduct, Basis.tensorProduct_apply, tensor_period_dualDistrib_tmul]

/-- **The coaction on a formal period of a tensor product**, in bases `d` and `e` of the two
de Rham modules:
`Δ [X ⊗ Y, δ, ω]^𝔪 = ∑ (j, j'), [X ⊗ Y, δ, dⱼ ⊗ eⱼ']^𝔪 ⊗ [X ⊗ Y, dⱼ* ⊠ eⱼ'*, ω]^𝔡𝔯`. -/
theorem coaction_pm_tensor (X Y : Realization.{u, v, w} R K) {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] (d : Basis κ R X.dR) (e : Basis κ' R Y.dR) (δ : Dual R (X.B ⊗[R] Y.B))
    (ω : X.dR ⊗[R] Y.dR) :
    coaction R K (pm (X.tensor Y) δ ω) =
      ∑ k : κ × κ', pm (X.tensor Y) δ (d k.1 ⊗ₜ[R] e k.2) ⊗ₜ[R]
        pdr (X.tensor Y) (dualDistrib R X.dR Y.dR (d.coord k.1 ⊗ₜ[R] e.coord k.2)) ω := by
  rw [coaction_pm (X.tensor Y) (d.tensorProduct e)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Basis.tensorProduct_apply', ← coord_tensorProduct]

/-- The comultiplication of a formal de Rham period of a tensor product, in bases `d` and `e` of
the two de Rham modules:
`Δ [X ⊗ Y, η, ω]^𝔡𝔯 = ∑ (j, j'), [X ⊗ Y, η, dⱼ ⊗ eⱼ']^𝔡𝔯 ⊗ [X ⊗ Y, dⱼ* ⊠ eⱼ'*, ω]^𝔡𝔯`. -/
theorem comul_pdr_tensor (X Y : Realization.{u, v, w} R K) {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] (d : Basis κ R X.dR) (e : Basis κ' R Y.dR) (η : Dual R (X.dR ⊗[R] Y.dR))
    (ω : X.dR ⊗[R] Y.dR) :
    Coalgebra.comul (R := R) (pdr (X.tensor Y) η ω) =
      ∑ k : κ × κ', pdr (X.tensor Y) η (d k.1 ⊗ₜ[R] e k.2) ⊗ₜ[R]
        pdr (X.tensor Y) (dualDistrib R X.dR Y.dR (d.coord k.1 ⊗ₜ[R] e.coord k.2)) ω := by
  rw [comul_pdr (X.tensor Y) (d.tensorProduct e)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Basis.tensorProduct_apply', ← coord_tensorProduct]

/-- The counit is multiplicative on the formal de Rham periods of a tensor product:
`ε [X ⊗ Y, η ⊠ η', ω ⊗ ω']^𝔡𝔯 = ε [X, η, ω]^𝔡𝔯 * ε [Y, η', ω']^𝔡𝔯`. -/
theorem counit_pdr_tensor (X Y : Realization.{u, v, w} R K) (η : Dual R X.dR) (η' : Dual R Y.dR)
    (ω : X.dR) (ω' : Y.dR) :
    Coalgebra.counit (R := R)
        (pdr (X.tensor Y) (dualDistrib R X.dR Y.dR (η ⊗ₜ[R] η')) (ω ⊗ₜ[R] ω')) =
      Coalgebra.counit (R := R) (pdr X η ω) * Coalgebra.counit (R := R) (pdr Y η' ω') := by
  simp

section Matrix

variable {m n m' n' : Type w'} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']

/-- **The periods of a tensor product of matrix realizations are the entries of the Kronecker
product**: the period of `ofMatrix R P ⊗ ofMatrix R Q` along the cycle `γᵢ ⊠ γᵢ'` and the form
`ωⱼ ⊗ ωⱼ'` is `P i j * Q i' j'`. -/
theorem tensor_ofMatrix_period (P : m → n → K) (Q : m' → n' → K) (i : m) (i' : m') (j : n)
    (j' : n') :
    ((ofMatrix R P).tensor (ofMatrix R Q)).period
        (dualDistrib R (m → R) (m' → R) (LinearMap.proj i ⊗ₜ[R] LinearMap.proj i'))
        (Pi.single j 1 ⊗ₜ[R] Pi.single j' 1) = P i j * Q i' j' := by
  simp

/-- **The coaction on a tensor product of matrix realizations**: with `γᵢ ⊠ γᵢ'` the product of
two coordinate functionals and `ωⱼ ⊗ ωⱼ'` the tensor product of two standard basis vectors,
`Δ [γᵢ ⊠ γᵢ', ωⱼ ⊗ ωⱼ']^𝔪 = ∑ (k, k'), [γᵢ ⊠ γᵢ', ωₖ ⊗ ωₖ']^𝔪 ⊗ [ωₖ* ⊠ ωₖ'*, ωⱼ ⊗ ωⱼ']^𝔡𝔯`. -/
theorem coaction_pm_tensor_ofMatrix (P : m → n → K) (Q : m' → n' → K) (i : m) (i' : m')
    (j : n) (j' : n') :
    coaction R K (pm ((ofMatrix R P).tensor (ofMatrix R Q))
        (dualDistrib R (m → R) (m' → R) (LinearMap.proj i ⊗ₜ[R] LinearMap.proj i'))
        (Pi.single j 1 ⊗ₜ[R] Pi.single j' 1)) =
      ∑ k : n × n', pm ((ofMatrix R P).tensor (ofMatrix R Q))
          (dualDistrib R (m → R) (m' → R) (LinearMap.proj i ⊗ₜ[R] LinearMap.proj i'))
          (Pi.single k.1 1 ⊗ₜ[R] Pi.single k.2 1) ⊗ₜ[R]
        pdr ((ofMatrix R P).tensor (ofMatrix R Q))
          (dualDistrib R (n → R) (n' → R) (LinearMap.proj k.1 ⊗ₜ[R] LinearMap.proj k.2))
          (Pi.single j 1 ⊗ₜ[R] Pi.single j' 1) := by
  rw [coaction_pm_tensor (ofMatrix R P) (ofMatrix R Q) (Pi.basisFun R n) (Pi.basisFun R n')]
  simp only [Pi.basisFun_apply, basisFun_coord]

end Matrix

end Periods

end Realization

end MotivicCoaction
