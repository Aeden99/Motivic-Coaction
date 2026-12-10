/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Perfect.Hopf

/-!
# Brown's formula for the single-valued period map

Let `σ` be an endomorphism of the `R`-algebra `K`, for instance complex conjugation on `ℂ`. The
single-valued period map `sv σ : 𝒫^𝔡𝔯 → K` on the formal de Rham periods of perfect realizations
is the period map of the comparison `(invComparison.conj σ).comp comparison`
(`MotivicCoaction.Perfect.SingleValued`). By the duality between composition of comparisons and
comultiplication, `Comparison.per_comp`, it is

`sv σ = m ∘ ((σ ∘ invPer) ⊗ per) ∘ Δ`   (`PerfectRealization.sv_eq`),

where `Δ : 𝒫(ω_dR, ω_dR) → 𝒫(ω_dR, ω_B) ⊗ 𝒫(ω_B, ω_dR)` is the comultiplication through the Betti
fibre and `m` is the multiplication of `K`. The left factor of `Δ x` is a formal matrix
coefficient between the de Rham and the Betti fibre, on which the inverse period map `invPer`
is defined; the right factor is a formal period. The antipode
`S : 𝒫(ω_dR, ω_B) → 𝒫(ω_B, ω_dR) = 𝒫^𝔪` of `MotivicCoaction.Tensor.Antipode` exchanges the two
fibres, and `invPer = per ∘ S` (`PerfectRealization.invPer_eq_per_comp_antipode`). Substituting
gives **Brown's formula** in the conventions of this repository,

`sv σ = m ∘ ((σ ∘ per ∘ S) ⊗ per) ∘ Δ`   (`PerfectRealization.sv_eq_antipode`).

In Brown's setting a real Frobenius acts on motivic periods themselves, and the analogous formula
with the real Frobenius in place of `σ` defines a single-valued map with values in motivic
periods, whose periods are the single-valued periods. Here `σ` acts on the values only, so the
formula is stated after the period map has been applied to both factors. What is left at the
level of formal periods is the element `(S ⊗ id) (Δ x)` of `𝒫^𝔪 ⊗ 𝒫^𝔪`, and `sv σ x` is obtained
from it by applying `σ ∘ per` to the left factor and `per` to the right factor, and multiplying
(`PerfectRealization.sv_eq_rTensor_antipode`). On a generator `[X, η, ω]^𝔡𝔯` of a perfect
realization `X`, with a finite basis `(bᵢ)` of its Betti module, this element is

`(S ⊗ id) (Δ [X, η, ω]^𝔡𝔯) = ∑ i, [X^∨, ev_{bᵢ}, η]^𝔪 ⊗ [X, bᵢ*, ω]^𝔪`

(`PerfectRealization.rTensor_antipode_comul_pdr`), whose left factors are formal periods of the
dual realization `X^∨`. Hence (`PerfectRealization.sv_pdr_eq_sum_dual`)

`sv [X, η, ω]^𝔡𝔯 = ∑ i, σ (per [X^∨, ev_{bᵢ}, η]^𝔪) * per [X, bᵢ*, ω]^𝔪`.

Since the period pairing of the dual is the inverse period pairing, `P^∨ (ev_x, η) = Q (η, x)`,
this is the formula `sv [X, η, ω]^𝔡𝔯 = ∑ i, σ (Q (η, bᵢ)) * P (bᵢ*, ω)` of
`PerfectRealization.sv_pdr` again.

For `σ = id`, Brown's formula together with the multiplicativity of `per` and the antipode
identity `m ∘ (S ⊗ id) ∘ Δ = η ∘ ε` of `MotivicCoaction.Tensor.Antipode` gives `sv id = ε`. This is
`PerfectRealization.sv_id`, proved earlier from `Q P = 1`; the derivation from the antipode is
checked by an `example` at the end of the file and is not stated as a new theorem.

## Main statements

* `MotivicCoaction.PerfectRealization.sv_eq_antipode`,
  `MotivicCoaction.PerfectRealization.sv_apply_eq_antipode`: Brown's formula
  `sv σ = m ∘ ((σ ∘ per ∘ S) ⊗ per) ∘ Δ`, and its applied form.
* `MotivicCoaction.PerfectRealization.sv_eq_rTensor_antipode`: the same formula through the
  element `(S ⊗ id) (Δ x)` of `𝒫^𝔪 ⊗ 𝒫^𝔪`.
* `MotivicCoaction.PerfectRealization.rTensor_antipode_comul_pdr`: this element on a generator.
* `MotivicCoaction.PerfectRealization.sv_pdr_eq_sum_dual`: the single-valued period of a
  generator through the periods of the dual realization.

## Implementation notes

The antipode exists for perfect realizations in the universe `PerfectRealization.{u, v, u} R K`
(`MotivicCoaction.Perfect.Hopf`), so the statements are made there.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

universe u v

namespace PerfectRealization

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

variable (σ : K →ₐ[R] K)

/-- **Brown's formula for the single-valued period map**: `sv σ = m ∘ ((σ ∘ per ∘ S) ⊗ per) ∘ Δ`.
Here `Δ` is the comultiplication of the formal de Rham periods through the Betti fibre, `S` is the
antipode from the formal matrix coefficients between the de Rham and the Betti fibre to formal
periods, and `m` is the multiplication of `K`. -/
theorem sv_eq_antipode :
    sv.{u, v, u} σ =
      LinearMap.mul' R K ∘ₗ
        TensorProduct.map
          (σ.toLinearMap ∘ₗ per R K ∘ₗ MatrixCoeff.antipode (deRhamFibre R K) (bettiFibre R K))
          (per R K) ∘ₗ
        MatrixCoeff.comul (deRhamFibre R K) (bettiFibre R K) (deRhamFibre R K) := by
  rw [sv_eq, invPer_eq_per_comp_antipode]

/-- Brown's formula applied to a formal de Rham period `x` with `Δ x = ∑ x' ⊗ x''`:
`sv σ x = ∑ σ (per (S x')) * per x''`. -/
theorem sv_apply_eq_antipode (x : DeRhamPeriods.{u, v, u} R K) :
    sv σ x =
      LinearMap.mul' R K
        (TensorProduct.map
          (σ.toLinearMap ∘ₗ per R K ∘ₗ MatrixCoeff.antipode (deRhamFibre R K) (bettiFibre R K))
          (per R K)
          (MatrixCoeff.comul (deRhamFibre R K) (bettiFibre R K) (deRhamFibre R K) x)) :=
  LinearMap.congr_fun (sv_eq_antipode σ) x

/-- **Brown's formula through formal periods**: the single-valued period map factors through the
map `(S ⊗ id) ∘ Δ : 𝒫^𝔡𝔯 → 𝒫^𝔪 ⊗ 𝒫^𝔪`, followed by `σ ∘ per` on the left factor, `per` on the
right factor and the multiplication of `K`. -/
theorem sv_eq_rTensor_antipode :
    sv.{u, v, u} σ =
      LinearMap.mul' R K ∘ₗ TensorProduct.map (σ.toLinearMap ∘ₗ per R K) (per R K) ∘ₗ
        (MatrixCoeff.antipode (deRhamFibre R K) (bettiFibre R K)).rTensor (Periods R K) ∘ₗ
          MatrixCoeff.comul (deRhamFibre R K) (bettiFibre R K) (deRhamFibre R K) := by
  refine LinearMap.ext fun x => ?_
  rw [sv_apply_eq_antipode]
  simp only [LinearMap.comp_apply, LinearMap.map_rTensor]
  rfl

/-- **The element `(S ⊗ id) (Δ x)` on a generator**: for a perfect realization `X` and a finite
basis `(bᵢ)` of its Betti module,
`(S ⊗ id) (Δ [X, η, ω]^𝔡𝔯) = ∑ i, [X^∨, ev_{bᵢ}, η]^𝔪 ⊗ [X, bᵢ*, ω]^𝔪`, where `ev_{bᵢ}` is the
evaluation at `bᵢ`, a functional on the Betti module `B*` of the dual realization. -/
theorem rTensor_antipode_comul_pdr (X : PerfectRealization.{u, v, u} R K) {ι : Type*}
    [Fintype ι] (b : Basis ι R X.B) (η : Dual R X.dR) (ω : X.dR) :
    (MatrixCoeff.antipode (deRhamFibre R K) (bettiFibre R K)).rTensor (Periods R K)
        (MatrixCoeff.comul (deRhamFibre R K) (bettiFibre R K) (deRhamFibre R K) (pdr X η ω)) =
      ∑ i, pm (dual X) (Dual.eval R X.B (b i)) η ⊗ₜ[R] pm X (b.coord i) ω := by
  rw [pdr, MatrixCoeff.comul_mk (F := deRhamFibre R K) (G := bettiFibre R K)
    (H := deRhamFibre R K) b η ω, map_sum]
  simp only [LinearMap.rTensor_tmul, antipode_mk_deRham_betti]
  rfl

/-- **The single-valued period of a generator through the periods of the dual realization**: for
a perfect realization `X` and a finite basis `(bᵢ)` of its Betti module,
`sv [X, η, ω]^𝔡𝔯 = ∑ i, σ (per [X^∨, ev_{bᵢ}, η]^𝔪) * per [X, bᵢ*, ω]^𝔪`. -/
theorem sv_pdr_eq_sum_dual (X : PerfectRealization.{u, v, u} R K) {ι : Type*} [Fintype ι]
    (b : Basis ι R X.B) (η : Dual R X.dR) (ω : X.dR) :
    sv σ (pdr X η ω) =
      ∑ i, σ (per R K (pm (dual X) (Dual.eval R X.B (b i)) η)) * per R K (pm X (b.coord i) ω) := by
  rw [sv_eq_rTensor_antipode, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    rTensor_antipode_comul_pdr X b η ω, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]

/- For `σ = id`, Brown's formula, the multiplicativity of the period map and the antipode identity
`m ∘ (S ⊗ id) ∘ Δ = η ∘ ε` give back `PerfectRealization.sv_id`. -/
example : sv.{u, v, u} (AlgHom.id R K) =
    Algebra.linearMap R K ∘ₗ MatrixCoeff.counit (deRhamFibre R K) := by
  have hm : LinearMap.mul' R K ∘ₗ TensorProduct.map (per.{u, v, u} R K) (per R K) =
      per R K ∘ₗ LinearMap.mul' R (Periods R K) :=
    TensorProduct.ext' fun x y => by simp
  have hη : per.{u, v, u} R K ∘ₗ Algebra.linearMap R (Periods R K) = Algebra.linearMap R K :=
    LinearMap.ext fun r => by simp [Algebra.algebraMap_eq_smul_one]
  rw [sv_eq_rTensor_antipode, AlgHom.toLinearMap_id, LinearMap.id_comp, ← LinearMap.comp_assoc,
    hm, LinearMap.comp_assoc,
    MatrixCoeff.mul_antipode_rTensor_comul (deRhamFibre R K) (bettiFibre R K),
    ← LinearMap.comp_assoc, hη]

end PerfectRealization

end MotivicCoaction
