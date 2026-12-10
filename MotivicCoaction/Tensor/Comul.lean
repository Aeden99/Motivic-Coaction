/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Tensor.Ring
public import MotivicCoaction.Comodule
public import MotivicCoaction.Period
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Bialgebra.Basic

/-!
# The coaction and the period map are multiplicative

Let `F`, `G`, `H` be fibres with tensor structures on a tensor quiver, so that the modules of
formal matrix coefficients between them are `R`-algebras (`MotivicCoaction.Tensor.Ring`). This
file proves that the comultiplication through the middle fibre,

`Δ : MatrixCoeff F H → MatrixCoeff F G ⊗ MatrixCoeff G H`,

is a homomorphism of algebras into the tensor product algebra, and that the counit
`MatrixCoeff F F → R` is one as well. The consequences are the following.

* `MatrixCoeff F F` is a bialgebra, an instance of Mathlib's `Bialgebra`. Its coalgebra structure
  is the one constructed in `MotivicCoaction.MatrixCoeff`. For `F = ω_dR` on a Tannakian category
  this is the bialgebra underlying the Hopf algebra `𝒫^𝔡𝔯` of de Rham periods.
* `MatrixCoeff F G` is a comodule algebra over `MatrixCoeff G G` on the right and over
  `MatrixCoeff F F` on the left: both coactions are homomorphisms of algebras. For `F = ω_B` and
  `G = ω_dR` the first statement says that the motivic coaction `Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯` is a ring
  homomorphism, so that for instance `Δ (a ^ 2) = (Δ a) ^ 2`.
* The period map of a comparison that respects the tensor structures (`Comparison.IsMonoidal`)
  is a homomorphism of algebras `MatrixCoeff F G →ₐ[R] K`, and every homomorphism of algebras is
  the period map of exactly one such comparison (`Comparison.perAlgEquiv`).

No braiding is used in this file. The algebras are commutative when the tensor structures are
braided, and all statements hold without that assumption.

## Why the comultiplication is multiplicative

Let `(bᵢ)` be a basis of `G X` and `(cⱼ)` a basis of `G Y`. Then the vectors `μ (bᵢ ⊗ cⱼ)` form a
basis of `G (X ⊗ Y)`, whose coordinate functionals are `(bᵢ* ⊠ cⱼ*) ∘ μ⁻¹`. Computing the
comultiplication of a product of generators in this basis gives

`Δ ([X, γ, v] * [Y, γ', v'])`
`  = ∑ i j, [X ⊗ Y, (γ ⊠ γ') ∘ μ⁻¹, μ (bᵢ ⊗ cⱼ)] ⊗ [X ⊗ Y, (bᵢ* ⊠ cⱼ*) ∘ μ⁻¹, μ (v ⊗ v')]`
`  = ∑ i j, ([X, γ, bᵢ] * [Y, γ', cⱼ]) ⊗ ([X, bᵢ*, v] * [Y, cⱼ*, v'])`
`  = (∑ i, [X, γ, bᵢ] ⊗ [X, bᵢ*, v]) * (∑ j, [Y, γ', cⱼ] ⊗ [Y, cⱼ*, v'])`,

which is `Δ [X, γ, v] * Δ [Y, γ', v']`. The unit is treated in the same way with the basis `ε 1`
of `G 𝟙`.

## Main definitions

* `MotivicCoaction.Fibre.Tensor.tensorBasis`, `MotivicCoaction.Fibre.Tensor.unitBasis`: the bases
  of `F (X ⊗ Y)` and of `F 𝟙` given by the tensor structure.
* `MotivicCoaction.MatrixCoeff.comulAlgHom`, `MotivicCoaction.MatrixCoeff.counitAlgHom`: the
  comultiplication and the counit as homomorphisms of algebras.
* `MotivicCoaction.MatrixCoeff.instBialgebra`: the bialgebra `MatrixCoeff F F`.
* `MotivicCoaction.Comparison.IsMonoidal`: compatibility of a comparison with tensor structures.
* `MotivicCoaction.Comparison.perAlgHom`: the period map of a monoidal comparison, as a
  homomorphism of algebras, and `MotivicCoaction.Comparison.perAlgEquiv`.

## Main statements

* `MotivicCoaction.MatrixCoeff.comul_mul`, `MotivicCoaction.MatrixCoeff.comul_one`.
* `MotivicCoaction.MatrixCoeff.counit_mul`, `MotivicCoaction.MatrixCoeff.counit_one`.
* `MotivicCoaction.MatrixCoeff.rightCoact_mul`, `MotivicCoaction.MatrixCoeff.leftCoact_mul`: the
  two coactions on `MatrixCoeff F G` are multiplicative.
* `MotivicCoaction.Comparison.per_mul`, `MotivicCoaction.Comparison.per_one`.
* `MotivicCoaction.Comparison.isMonoidal_comp`: a composite of monoidal comparisons is monoidal,
  and `MotivicCoaction.Comparison.perAlgHom_comp`: its period homomorphism is the convolution of
  the two period homomorphisms along the comultiplication.
-/

@[expose] public section

open scoped TensorProduct

open Module

namespace MotivicCoaction

open TensorQuiver

variable {R : Type*} [CommRing R] {C : Type*} [Quiver C]

/-- The coordinate functionals of a tensor product basis are the tensor products of the
coordinate functionals: `(b ⊗ c)(i, j)* = bᵢ* ⊠ cⱼ*`. -/
theorem coord_tensorProduct {M N ι κ : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (b : Basis ι R M) (c : Basis κ R N) (i : ι) (j : κ) :
    (b.tensorProduct c).coord (i, j) =
      TensorProduct.dualDistrib R M N (b.coord i ⊗ₜ[R] c.coord j) :=
  TensorProduct.ext' fun m n => by simp [Basis.coord_apply, mul_comm]

namespace Fibre.Tensor

variable [TensorQuiver C] (F : Fibre R C) [F.Tensor]

/-- The basis `μ (bᵢ ⊗ cⱼ)` of `F (X ⊗ Y)` built from a basis `(bᵢ)` of `F X` and a basis `(cⱼ)` of
`F Y`. -/
noncomputable def tensorBasis {X Y : C} {ι κ : Type*} (b : Basis ι R (F.obj X))
    (c : Basis κ R (F.obj Y)) : Basis (ι × κ) R (F.obj (tensorObj X Y)) :=
  (b.tensorProduct c).map (μ F X Y)

@[simp]
theorem tensorBasis_apply {X Y : C} {ι κ : Type*} (b : Basis ι R (F.obj X))
    (c : Basis κ R (F.obj Y)) (i : ι) (j : κ) :
    tensorBasis F b c (i, j) = μ F X Y (b i ⊗ₜ[R] c j) := by
  simp [tensorBasis]

/-- The coordinate functionals of the basis `μ (bᵢ ⊗ cⱼ)` of `F (X ⊗ Y)` are the functionals
`(bᵢ* ⊠ cⱼ*) ∘ μ⁻¹`. -/
theorem tensorBasis_coord {X Y : C} {ι κ : Type*} (b : Basis ι R (F.obj X))
    (c : Basis κ R (F.obj Y)) (i : ι) (j : κ) :
    (tensorBasis F b c).coord (i, j) =
      TensorProduct.dualDistrib R _ _ (b.coord i ⊗ₜ[R] c.coord j) ∘ₗ
        (μ F X Y).symm.toLinearMap := by
  rw [← coord_tensorProduct]
  rfl

/-- The basis of `F 𝟙` that consists of the single vector `ε 1`. -/
noncomputable def unitBasis : Basis Unit R (F.obj (unit C)) :=
  (Basis.singleton Unit R).map (ε F)

@[simp]
theorem unitBasis_apply (i : Unit) : unitBasis F i = ε F 1 := by
  simp [unitBasis]

/-- The coordinate functional of the basis `ε 1` of `F 𝟙` is `ε⁻¹`. -/
theorem unitBasis_coord (i : Unit) : (unitBasis F).coord i = (ε F).symm.toLinearMap := by
  ext w
  simp [unitBasis, Basis.coord_apply]

end Fibre.Tensor

namespace MatrixCoeff

open Fibre.Tensor

section Comul

variable [TensorQuiver C] {F G H : Fibre R C} [F.Tensor] [G.Tensor] [H.Tensor]

/-- The comultiplication is multiplicative on generators. The proof computes it in the basis
`μ (bᵢ ⊗ cⱼ)` of the middle module `G (X ⊗ Y)`. -/
theorem comul_mk_mul_mk {X Y : C} (γ : Dual R (F.obj X)) (v : H.obj X) (γ' : Dual R (F.obj Y))
    (v' : H.obj Y) :
    comul F G H (mk F H X γ v * mk F H Y γ' v') =
      comul F G H (mk F H X γ v) * comul F G H (mk F H Y γ' v') := by
  have b := Free.chooseBasis R (G.obj X)
  have c := Free.chooseBasis R (G.obj Y)
  rw [mk_mul_mk, comul_mk (tensorBasis G b c), comul_mk b, comul_mk c, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mk_mul_mk, mk_mul_mk, tensorBasis_apply,
    tensorBasis_coord]

variable (F G H) in
/-- **The comultiplication preserves the unit**: `Δ 1 = 1 ⊗ 1`. -/
@[simp]
theorem comul_one : comul F G H 1 = 1 := by
  rw [one_def, comul_mk (unitBasis G), Fintype.sum_unique, unitBasis_apply, unitBasis_coord,
    Algebra.TensorProduct.one_def, one_def, one_def]

/-- **The comultiplication is multiplicative**: `Δ (a * b) = Δ a * Δ b` in the tensor product
algebra `MatrixCoeff F G ⊗ MatrixCoeff G H`. With `F = ω_B` and `G = H = ω_dR` this says that the
motivic coaction is a ring homomorphism. -/
@[simp]
theorem comul_mul (a b : MatrixCoeff F H) :
    comul F G H (a * b) = comul F G H a * comul F G H b :=
  map_mul_of_mk (comul F G H) (fun _ _ γ v γ' v' => comul_mk_mul_mk γ v γ' v') a b

variable (F G H) in
/-- **The comultiplication of formal matrix coefficients as a homomorphism of algebras**
`MatrixCoeff F H →ₐ[R] MatrixCoeff F G ⊗[R] MatrixCoeff G H`. -/
noncomputable def comulAlgHom : MatrixCoeff F H →ₐ[R] MatrixCoeff F G ⊗[R] MatrixCoeff G H :=
  AlgHom.ofLinearMap (comul F G H) (comul_one F G H) comul_mul

@[simp]
theorem comulAlgHom_apply (a : MatrixCoeff F H) : comulAlgHom F G H a = comul F G H a :=
  rfl

@[simp]
theorem toLinearMap_comulAlgHom : (comulAlgHom F G H).toLinearMap = comul F G H :=
  rfl

@[simp]
theorem comul_pow (a : MatrixCoeff F H) (n : ℕ) : comul F G H (a ^ n) = comul F G H a ^ n :=
  map_pow (comulAlgHom F G H) a n

@[simp]
theorem comul_algebraMap (r : R) :
    comul F G H (algebraMap R (MatrixCoeff F H) r) =
      algebraMap R (MatrixCoeff F G ⊗[R] MatrixCoeff G H) r :=
  (comulAlgHom F G H).commutes r

end Comul

section Counit

variable [TensorQuiver C] {F : Fibre R C} [F.Tensor]

variable (F) in
/-- **The counit preserves the unit.** -/
@[simp]
theorem counit_one : counit F 1 = 1 := by
  simp [one_def]

/-- **The counit is multiplicative**: on generators, `(γ ⊠ γ') (v ⊗ v') = γ v * γ' v'`. -/
@[simp]
theorem counit_mul (a b : MatrixCoeff F F) : counit F (a * b) = counit F a * counit F b :=
  map_mul_of_mk (counit F) (fun _ _ γ v γ' v' => by simp [mk_mul_mk]) a b

variable (F) in
/-- **The counit of formal matrix coefficients as a homomorphism of algebras**
`MatrixCoeff F F →ₐ[R] R`. -/
noncomputable def counitAlgHom : MatrixCoeff F F →ₐ[R] R :=
  AlgHom.ofLinearMap (counit F) (counit_one F) counit_mul

@[simp]
theorem counitAlgHom_apply (a : MatrixCoeff F F) : counitAlgHom F a = counit F a :=
  rfl

@[simp]
theorem toLinearMap_counitAlgHom : (counitAlgHom F).toLinearMap = counit F :=
  rfl

@[simp]
theorem counit_pow (a : MatrixCoeff F F) (n : ℕ) : counit F (a ^ n) = counit F a ^ n :=
  map_pow (counitAlgHom F) a n

@[simp]
theorem counit_algebraMap (r : R) : counit F (algebraMap R (MatrixCoeff F F) r) = r :=
  (counitAlgHom F).commutes r

/-- **The bialgebra of formal matrix coefficients of one fibre** with a tensor structure. The
comultiplication and the counit of the coalgebra `MatrixCoeff F F` are homomorphisms of algebras.
For `F = ω_dR` on a Tannakian category this is the bialgebra underlying the Hopf algebra `𝒫^𝔡𝔯` of
de Rham periods. Its coalgebra structure is `instCoalgebra F` by definition, see
`bialgebra_toCoalgebra`. -/
noncomputable instance instBialgebra : Bialgebra R (MatrixCoeff F F) :=
  Bialgebra.mk' R (MatrixCoeff F F) (counit_one F) (counit_mul _ _) (comul_one F F F)
    (comul_mul _ _)

variable (F) in
/-- The coalgebra underlying the bialgebra `MatrixCoeff F F` is the coalgebra of
`MotivicCoaction.MatrixCoeff`, by definition. -/
theorem bialgebra_toCoalgebra :
    (Bialgebra.toCoalgebra : Coalgebra R (MatrixCoeff F F)) = instCoalgebra F :=
  rfl

variable (F) in
theorem bialgebra_comulAlgHom : Bialgebra.comulAlgHom R (MatrixCoeff F F) = comulAlgHom F F F :=
  rfl

variable (F) in
theorem bialgebra_counitAlgHom : Bialgebra.counitAlgHom R (MatrixCoeff F F) = counitAlgHom F :=
  rfl

end Counit

section ComoduleAlgebra

variable [TensorQuiver C] {F G : Fibre R C} [F.Tensor] [G.Tensor]

/-- **Formal matrix coefficients are a right comodule algebra** over the bialgebra of the
right-hand fibre, in the sense that the coaction is multiplicative. For `F = ω_B` and `G = ω_dR`
this says that the motivic coaction `Δ : 𝒫^𝔪 → 𝒫^𝔪 ⊗ 𝒫^𝔡𝔯` satisfies `Δ (a * b) = Δ a * Δ b`. -/
theorem rightCoact_mul (a b : MatrixCoeff F G) :
    RightComodule.coact (R := R) (A := MatrixCoeff G G) (a * b) =
      RightComodule.coact (R := R) (A := MatrixCoeff G G) a *
        RightComodule.coact (R := R) (A := MatrixCoeff G G) b :=
  comul_mul a b

variable (F G) in
/-- The right coaction on formal matrix coefficients preserves the unit. -/
theorem rightCoact_one :
    RightComodule.coact (R := R) (A := MatrixCoeff G G) (1 : MatrixCoeff F G) = 1 :=
  comul_one F G G

/-- **Formal matrix coefficients are a left comodule algebra** over the bialgebra of the
left-hand fibre, in the sense that the coaction is multiplicative. -/
theorem leftCoact_mul (a b : MatrixCoeff F G) :
    LeftComodule.coact (R := R) (A := MatrixCoeff F F) (a * b) =
      LeftComodule.coact (R := R) (A := MatrixCoeff F F) a *
        LeftComodule.coact (R := R) (A := MatrixCoeff F F) b :=
  comul_mul a b

variable (F G) in
/-- The left coaction on formal matrix coefficients preserves the unit. -/
theorem leftCoact_one :
    LeftComodule.coact (R := R) (A := MatrixCoeff F F) (1 : MatrixCoeff F G) = 1 :=
  comul_one F F G

end ComoduleAlgebra

end MatrixCoeff

namespace Comparison

open MatrixCoeff Fibre.Tensor

section IsMonoidal

variable [TensorQuiver C] {F G : Fibre R C} [F.Tensor] [G.Tensor] {K : Type*} [Ring K]
  [Algebra R K]

/-- A comparison between two fibres with tensor structures is *monoidal* when it is compatible
with these structures. This means that the period of `v ⊗ v'` along `γ ⊗ γ'` is the product of the
periods of `v` along `γ` and of `v'` along `γ'`, and that the period of the unit is `1`. For the
comparison between de Rham and Betti cohomology the first condition is an instance of Fubini's
theorem. The algebra `K` of values is not assumed to be commutative. -/
class IsMonoidal (c : Comparison F G K) : Prop where
  /-- Periods of a tensor product are products of periods:
  `⟨(γ ⊠ γ') ∘ μ_F⁻¹, μ_G (v ⊗ v')⟩ = ⟨γ, v⟩ * ⟨γ', v'⟩`. -/
  pairing_tensor (c) : ∀ (X Y : C) (γ : Dual R (F.obj X)) (v : G.obj X) (γ' : Dual R (F.obj Y))
    (v' : G.obj Y),
    c.pairing (tensorObj X Y)
        (TensorProduct.dualDistrib R _ _ (γ ⊗ₜ[R] γ') ∘ₗ (μ F X Y).symm.toLinearMap)
        (μ G X Y (v ⊗ₜ[R] v')) =
      c.pairing X γ v * c.pairing Y γ' v'
  /-- The period of the unit is one: `⟨ε_F⁻¹, ε_G 1⟩ = 1`. -/
  pairing_unit (c) : c.pairing (unit C) (ε F).symm.toLinearMap (ε G 1) = 1

/-- **The period map of a monoidal comparison preserves the unit.** -/
@[simp]
theorem per_one (c : Comparison F G K) [c.IsMonoidal] : c.per 1 = 1 := by
  rw [one_def, per_mk, IsMonoidal.pairing_unit]

/-- **The period map of a monoidal comparison is multiplicative.** -/
@[simp]
theorem per_mul (c : Comparison F G K) [c.IsMonoidal] (a b : MatrixCoeff F G) :
    c.per (a * b) = c.per a * c.per b :=
  map_mul_of_mk c.per (fun X Y γ v γ' v' => by
    rw [mk_mul_mk, per_mk, per_mk, per_mk, IsMonoidal.pairing_tensor]) a b

/-- **The period map of a monoidal comparison as a homomorphism of algebras**
`MatrixCoeff F G →ₐ[R] K`. For the comparison between de Rham and Betti cohomology this is the
period homomorphism `per : 𝒫^𝔪 → ℂ`. -/
noncomputable def perAlgHom (c : Comparison F G K) [c.IsMonoidal] : MatrixCoeff F G →ₐ[R] K :=
  AlgHom.ofLinearMap c.per c.per_one c.per_mul

@[simp]
theorem perAlgHom_apply (c : Comparison F G K) [c.IsMonoidal] (a : MatrixCoeff F G) :
    c.perAlgHom a = c.per a :=
  rfl

@[simp]
theorem toLinearMap_perAlgHom (c : Comparison F G K) [c.IsMonoidal] :
    c.perAlgHom.toLinearMap = c.per :=
  rfl

@[simp]
theorem per_pow (c : Comparison F G K) [c.IsMonoidal] (a : MatrixCoeff F G) (n : ℕ) :
    c.per (a ^ n) = c.per a ^ n :=
  map_pow c.perAlgHom a n

@[simp]
theorem per_algebraMap (c : Comparison F G K) [c.IsMonoidal] (r : R) :
    c.per (algebraMap R (MatrixCoeff F G) r) = algebraMap R K r :=
  c.perAlgHom.commutes r

/-- A comparison is monoidal as soon as its period map preserves the unit and products. -/
theorem IsMonoidal.of_per {c : Comparison F G K} (h_one : c.per 1 = 1)
    (h_mul : ∀ a b, c.per (a * b) = c.per a * c.per b) : c.IsMonoidal where
  pairing_tensor X Y γ v γ' v' := by rw [← per_mk, ← mk_mul_mk, h_mul, per_mk, per_mk]
  pairing_unit := by rw [← per_mk, ← one_def, h_one]

/-- A comparison is monoidal if and only if its period map preserves the unit and products. -/
theorem isMonoidal_iff (c : Comparison F G K) :
    c.IsMonoidal ↔ c.per 1 = 1 ∧ ∀ a b, c.per (a * b) = c.per a * c.per b :=
  ⟨fun _ => ⟨c.per_one, c.per_mul⟩, fun h => .of_per h.1 h.2⟩

/-- The comparison attached to a homomorphism of algebras out of the formal matrix coefficients
is monoidal. -/
instance isMonoidal_ofLinear (φ : MatrixCoeff F G →ₐ[R] K) :
    (ofLinear φ.toLinearMap).IsMonoidal :=
  .of_per (by simp) (by simp)

/-- **Formal matrix coefficients are the universal recipient of a monoidal comparison.** A
monoidal comparison with values in an `R`-algebra `K` is the same thing as a homomorphism of
algebras `MatrixCoeff F G →ₐ[R] K`, namely its period map. This is the multiplicative refinement
of `Comparison.perEquiv`. It says that the `K`-valued points of the ring of formal matrix
coefficients are the monoidal comparisons. For the fibre functors of a Tannakian category these
are the isomorphisms of tensor functors between the two fibre functors over `K`, an
identification which is not formalized here. -/
noncomputable def perAlgEquiv :
    {c : Comparison F G K // c.IsMonoidal} ≃ (MatrixCoeff F G →ₐ[R] K) where
  toFun c := haveI := c.2; c.1.perAlgHom
  invFun φ := ⟨ofLinear φ.toLinearMap, isMonoidal_ofLinear φ⟩
  left_inv c := Subtype.ext (ofLinear_per c.1)
  right_inv φ := AlgHom.ext fun a => by simp

@[simp]
theorem perAlgEquiv_apply (c : {c : Comparison F G K // c.IsMonoidal}) (a : MatrixCoeff F G) :
    perAlgEquiv c a = c.1.per a :=
  rfl

@[simp]
theorem perAlgEquiv_symm_pairing (φ : MatrixCoeff F G →ₐ[R] K) (X : C) (γ : Dual R (F.obj X))
    (v : G.obj X) :
    (perAlgEquiv.symm φ).1.pairing X γ v = φ (MatrixCoeff.mk F G X γ v) :=
  rfl

end IsMonoidal

section Comp

variable [TensorQuiver C] {F G H : Fibre R C} [F.Tensor] [G.Tensor] [H.Tensor] {K : Type*}
  [CommRing K] [Algebra R K]

/-- The evaluation comparison of a fibre with itself is monoidal. Its period map is the counit,
which is multiplicative. -/
instance isMonoidal_refl : (refl F K).IsMonoidal :=
  .of_per (by simp [per_refl]) fun a b => by simp [per_refl]

/-- The period map of a composite of monoidal comparisons is the convolution of the two period
homomorphisms along the comultiplication. This is `Comparison.per_comp` with every map a
homomorphism of algebras. -/
theorem per_comp_eq_productMap (c : Comparison F G K) (d : Comparison G H K) [c.IsMonoidal]
    [d.IsMonoidal] :
    (c.comp d).per =
      ((Algebra.TensorProduct.productMap c.perAlgHom d.perAlgHom).comp
        (comulAlgHom F G H)).toLinearMap := by
  have h : LinearMap.mul' R K ∘ₗ TensorProduct.map c.per d.per =
      (Algebra.TensorProduct.productMap c.perAlgHom d.perAlgHom).toLinearMap :=
    TensorProduct.ext' fun a b => by simp
  rw [per_comp, ← LinearMap.comp_assoc, h]
  rfl

/-- **A composite of monoidal comparisons is monoidal.** For `F = ω_B` and `G = H = ω_dR` this says
that twisting a monoidal comparison by a monoidal point of the de Rham side gives a monoidal
comparison again. -/
instance isMonoidal_comp (c : Comparison F G K) (d : Comparison G H K) [c.IsMonoidal]
    [d.IsMonoidal] : (c.comp d).IsMonoidal :=
  .of_per (by rw [per_comp_eq_productMap, AlgHom.toLinearMap_apply, map_one]) fun a b => by
    simp only [per_comp_eq_productMap, AlgHom.toLinearMap_apply, map_mul]

/-- **The period homomorphism of a composite** is the convolution of the two period
homomorphisms: `per (c.comp d) = m ∘ (per c ⊗ per d) ∘ Δ` as homomorphisms of algebras. -/
theorem perAlgHom_comp (c : Comparison F G K) (d : Comparison G H K) [c.IsMonoidal]
    [d.IsMonoidal] :
    (c.comp d).perAlgHom =
      (Algebra.TensorProduct.productMap c.perAlgHom d.perAlgHom).comp (comulAlgHom F G H) :=
  AlgHom.ext fun a => LinearMap.congr_fun (per_comp_eq_productMap c d) a

end Comp

end Comparison

end MotivicCoaction
