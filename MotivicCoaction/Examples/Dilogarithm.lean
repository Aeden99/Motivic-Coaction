/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Examples.KummerPowers
public import MotivicCoaction.Realization.Matrix
public import Mathlib.Data.Fin.Embedding

/-!
# The dilogarithm realization and the coaction on the dilogarithm

For `x ≠ 0, 1` the dilogarithm `Li₂ x` is a period of a mixed Tate motive `M` of rank three. In a
basis of cycles `γ₀, γ₁, γ₂` and of de Rham classes `ω₀, ω₁, ω₂` adapted to its weight
filtration, its period matrix is

`P = !![1, Li₁ x, Li₂ x; 0, 2πi, 2πi log x; 0, 0, (2πi)²]`,   `P i j = ∫_{γᵢ} ωⱼ`,

with `Li₁ x = -log (1 - x)`.

**The weight filtration.** `M` has a weight filtration `W₀ M ⊂ W₂ M ⊂ W₄ M = M` whose graded
pieces are `ℚ(0)`, `ℚ(-1)` and `ℚ(-2)`, with periods `1`, `2πi` and `(2πi)²`; these are the
diagonal entries of `P`. The forms `ω₀, …, ωⱼ` span the de Rham realization of `W_{2j} M`, and the
cycle `γᵢ` vanishes on `W_{2j} M` for `j < i`, which is why `P` is upper triangular. The two
extensions that make up `M` are visible as blocks of `P`.

* The subobject `W₂ M` is a Kummer motive, an extension of `ℚ(-1)` by `ℚ(0)`, with period
  matrix the upper left block `!![1, Li₁ x; 0, 2πi]`. Since `Li₁ x = -log (1 - x)`, it is the
  Kummer motive of `1 / (1 - x)`.
* The quotient `M / W₀ M` is the Tate twist of the Kummer motive of `x`, the tensor product
  `K_x ⊗ ℚ(-1)`. Its period matrix is the lower right block `!![2πi, 2πi log x; 0, (2πi)²]`, the
  Kronecker product of `!![1, log x; 0, 2πi]` and `(2πi)`.

**What is formalized.** As in `MotivicCoaction.Examples.Kummer`, the entries are parameters, not
integrals: for arbitrary `li₁ li₂ ℓ t` in a commutative `R`-algebra `K`, standing for `Li₁ x`,
`Li₂ x`, `log x` and `2πi`, the realization `MotivicCoaction.Dilog.dilog` is the matrix realization
with period matrix `!![1, li₁, li₂; 0, t, t * ℓ; 0, 0, t ^ 2]`. That these numbers are the
integrals of anything, and that `M` comes from geometry, is not proved. What is used are two
morphisms of realizations, built from the blocks by `MotivicCoaction.Realization.blockIncl` and
`MotivicCoaction.Realization.blockProj`: the inclusion of the upper left block, a Kummer
realization with parameter `li₁`, and the projection `M → K_x ⊗ ℚ(-1)` onto the lower right
block. Both are morphisms of mixed Tate motives, so the identities below are images of identities
between motivic periods.

The relations attached to these two morphisms compute both formal period matrices,

`P^𝔪 = !![1, Li₁^𝔪, Li₂^𝔪; 0, 𝕃^𝔪, log^𝔪 * 𝕃^𝔪; 0, 0, (𝕃^𝔪)²]`,

`P^𝔡𝔯 = !![1, Li₁^𝔡𝔯, Li₂^𝔡𝔯; 0, 𝕃^𝔡𝔯, log^𝔡𝔯 * 𝕃^𝔡𝔯; 0, 0, (𝕃^𝔡𝔯)²]`,

where `Li₁^𝔪 = Kummer.logm R li₁ t` and `log^𝔪 = Kummer.logm R ℓ t` are the formal logarithms of
the two Kummer realizations, `𝕃^𝔪 = Kummer.lefm R t` is the Lefschetz period, and
`Li₂^𝔪 = [M, γ₀, ω₂]^𝔪`, `Li₂^𝔡𝔯 = [M, ω₀*, ω₂]^𝔡𝔯` are new.

**Why the entries in the middle of the last column are products.** The entry
`[M, ω₁*, ω₂]^𝔡𝔯` only involves the classes `ω₁, ω₂` of the quotient. The relation attached to the
projection `M → K_x ⊗ ℚ(-1)` identifies it with a formal de Rham period of the tensor product, and
formal de Rham periods of a tensor product are products of formal de Rham periods of the factors
(`MotivicCoaction.Realization.pdr_ofMatrix_mul_pdr_ofMatrix`). So the entry is
`log^𝔡𝔯 * 𝕃^𝔡𝔯`, in agreement with its period `2πi log x` being a product. The Betti entry
`[M, γ₁, ω₂]^𝔪 = log^𝔪 * 𝕃^𝔪` is obtained in the same way. In the unipotent quotient, where
`𝕃^𝔡𝔯` becomes `1`, the de Rham product becomes `log^𝔲`.

**The coaction.** The first row of `Δ P^𝔪 = P^𝔪 ⊗ P^𝔡𝔯` is the coaction on the dilogarithm,

`Δ Li₂^𝔪 = 1 ⊗ Li₂^𝔡𝔯 + Li₁^𝔪 ⊗ log^𝔡𝔯 * 𝕃^𝔡𝔯 + Li₂^𝔪 ⊗ (𝕃^𝔡𝔯)²`,

and its image under the unipotent coaction is `Δ Li₂ = 1 ⊗ Li₂ + Li₁ ⊗ log + Li₂ ⊗ 1`, the
formula of the physics literature.

**The Rogers combination.** Since the coaction is a homomorphism of rings, it is also computed on
`Li₁^𝔪 * log^𝔪`. Twice the Rogers dilogarithm,
`2 Li₂ x + log x log (1 - x) = 2 Li₂ x - Li₁ x log x`, then has the unipotent coaction

`Δ x = 1 ⊗ x^𝔲 + (Li₁^𝔪 ⊗ log^𝔲 - log^𝔪 ⊗ Li₁^𝔲) + x ⊗ 1`,

whose middle term is antisymmetric in the two logarithms. It only sees the antisymmetric tensor
`Li₁ ∧ log`, the image of `x ∧ (1 - x)`, which is the shape of the relations defining the Bloch
group. The Bloch–Wigner function `D x = Im Li₂ x + arg (1 - x) log |x|` is a single-valued version
of this combination. Neither the Bloch group, nor single-valuedness, nor the five-term relation is
formalized here, and the discontinuities of the dilogarithm are not treated.

## Main definitions

* `MotivicCoaction.Dilog.dilog`: the dilogarithm realization.
* `MotivicCoaction.Dilog.ofKummer`: the inclusion of the Kummer realization of `Li₁`.
* `MotivicCoaction.Dilog.toLower`, `MotivicCoaction.Dilog.toKummerTensorLefschetz`: the
  projection onto the Tate twist of the Kummer realization of `log`.
* `MotivicCoaction.Dilog.dilogm`, `MotivicCoaction.Dilog.dilogdr`, `MotivicCoaction.Dilog.dilogu`:
  the formal, formal de Rham and unipotent de Rham dilogarithms.

## Main statements

* `MotivicCoaction.Dilog.pm_dilog`, `MotivicCoaction.Dilog.pdr_dilog`: the two formal period
  matrices.
* `MotivicCoaction.Dilog.coaction_dilogm`: the coaction on the dilogarithm.
* `MotivicCoaction.Dilog.comul_dilogdr`: the coproduct of the de Rham dilogarithm.
* `MotivicCoaction.Dilog.per_dilogm`: the period of the formal dilogarithm is `li₂`.
* `MotivicCoaction.Dilog.unipotentCoaction_dilogm`: `Δ Li₂ = 1 ⊗ Li₂ + Li₁ ⊗ log + Li₂ ⊗ 1`.
* `MotivicCoaction.Dilog.coaction_logm_mul_logm`,
  `MotivicCoaction.Dilog.unipotentCoaction_two_dilogm_sub`: the coaction on `Li₁^𝔪 * log^𝔪` and
  on twice the Rogers dilogarithm.
-/

@[expose] public section

open scoped TensorProduct

open Module CategoryTheory

namespace MotivicCoaction

open Realization

namespace Dilog

universe u v

variable (R : Type u) {K : Type v} [CommRing R] [CommRing K] [Algebra R K]

/-- The period matrix of the dilogarithm,
`!![1, li₁, li₂; 0, t, t * ℓ; 0, 0, t ^ 2]`, with `li₁` in place of `Li₁ x = -log (1 - x)`,
`li₂` in place of `Li₂ x`, `ℓ` in place of `log x` and `t` in place of `2πi`. -/
abbrev dilogMatrix (li₁ li₂ ℓ t : K) : Fin 3 → Fin 3 → K :=
  ![![1, li₁, li₂], ![0, t, t * ℓ], ![0, 0, t ^ 2]]

/-- The dilogarithm realization, the matrix realization with period matrix
`!![1, li₁, li₂; 0, t, t * ℓ; 0, 0, t ^ 2]`. -/
noncomputable abbrev dilog (li₁ li₂ ℓ t : K) : Realization.{u, v, u} R K :=
  ofMatrix R (dilogMatrix li₁ li₂ ℓ t)

/-- The embedding of `Fin 2 × Fin 1` onto the last two indices of `Fin 3`, `(a, b) ↦ a + 1`. It
indexes the lower right block of the period matrix of the dilogarithm, which is the Kronecker
product of a `2 × 2` and a `1 × 1` matrix. -/
def lowerIndex : Fin 2 × Fin 1 ↪ Fin 3 where
  toFun a := a.1.succ
  inj' _ _ h := Prod.ext (Fin.succ_injective _ h) (Subsingleton.elim _ _)

@[simp]
theorem lowerIndex_apply (a : Fin 2 × Fin 1) : lowerIndex a = a.1.succ :=
  rfl

/-- The Kronecker product of the period matrix `!![1, ℓ; 0, t]` of the Kummer realization with
the period matrix `!![t]` of the Lefschetz realization. -/
abbrev lowerMatrix (ℓ t : K) : Fin 2 × Fin 1 → Fin 2 × Fin 1 → K :=
  fun a b => ![![1, ℓ], ![0, t]] a.1 b.1 * ![![t]] a.2 b.2

section Blocks

variable (li₁ li₂ ℓ t : K)

/-- The upper left block of the period matrix of the dilogarithm is the period matrix of the
Kummer realization with parameter `li₁`. -/
theorem dilogMatrix_castSucc (i j : Fin 2) :
    dilogMatrix li₁ li₂ ℓ t (Fin.castSuccEmb i) (Fin.castSuccEmb j) =
      ![![1, li₁], ![0, t]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The last row of the period matrix of the dilogarithm vanishes on the first two columns. -/
theorem dilogMatrix_of_notMem_castSucc :
    ∀ i ∉ Set.range (Fin.castSuccEmb : Fin 2 ↪ Fin 3), ∀ j,
      dilogMatrix li₁ li₂ ℓ t i (Fin.castSuccEmb j) = 0 := by
  intro i hi j
  fin_cases i
  · exact absurd ⟨0, rfl⟩ hi
  · exact absurd ⟨1, rfl⟩ hi
  · fin_cases j <;> rfl

/-- The lower right block of the period matrix of the dilogarithm is the Kronecker product of the
period matrix of the Kummer realization with parameter `ℓ` and that of the Lefschetz
realization. -/
theorem dilogMatrix_lowerIndex (a b : Fin 2 × Fin 1) :
    dilogMatrix li₁ li₂ ℓ t (lowerIndex a) (lowerIndex b) = lowerMatrix ℓ t a b := by
  fin_cases a <;> fin_cases b
  · exact (one_mul t).symm
  · exact mul_comm t ℓ
  · exact (zero_mul t).symm
  · exact sq t

/-- The last two rows of the period matrix of the dilogarithm vanish on the first column. -/
theorem dilogMatrix_lowerIndex_of_notMem :
    ∀ a, ∀ j ∉ Set.range lowerIndex, dilogMatrix li₁ li₂ ℓ t (lowerIndex a) j = 0 := by
  intro a j hj
  fin_cases j
  · fin_cases a <;> rfl
  · exact absurd ⟨(0, 0), rfl⟩ hj
  · exact absurd ⟨(1, 0), rfl⟩ hj

/-- **The Kummer realization of `Li₁` is a subobject of the dilogarithm realization**: on both
sides, the inclusion of the first two coordinates. It realizes the inclusion `W₂ M → M`. -/
noncomputable def ofKummer : Kummer.kummer R li₁ t ⟶ dilog R li₁ li₂ ℓ t :=
  blockIncl R _ _ Fin.castSuccEmb Fin.castSuccEmb (dilogMatrix_castSucc li₁ li₂ ℓ t)
    (dilogMatrix_of_notMem_castSucc li₁ li₂ ℓ t)

/-- **The Tate twist of the Kummer realization of `log` is a quotient of the dilogarithm
realization**: on both sides, the projection onto the last two coordinates. It realizes the
projection `M → M / W₀ M = K_x ⊗ ℚ(-1)`, written with the matrix realization of the Kronecker
product. -/
noncomputable def toLower : dilog R li₁ li₂ ℓ t ⟶ ofMatrix R (lowerMatrix ℓ t) :=
  blockProj R _ _ lowerIndex lowerIndex (dilogMatrix_lowerIndex li₁ li₂ ℓ t)
    (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t)

/-- The projection of the dilogarithm realization onto the tensor product of the Kummer
realization of `log` with the Lefschetz realization. -/
noncomputable def toKummerTensorLefschetz :
    dilog R li₁ li₂ ℓ t ⟶ (Kummer.kummer R ℓ t).tensor (Kummer.lefschetz R t) :=
  toLower R li₁ li₂ ℓ t ≫ (tensorOfMatrixIso R ![![1, ℓ], ![0, t]] ![![t]]).inv

end Blocks

section Generators

variable (li₁ li₂ ℓ t : K)

/-- The formal dilogarithm `Li₂^𝔪 = [M, γ₀, ω₂]^𝔪`, whose period is `li₂`. -/
noncomputable def dilogm : Periods.{u, v, u} R K :=
  pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 2 1)

/-- The formal de Rham dilogarithm `Li₂^𝔡𝔯 = [M, ω₀*, ω₂]^𝔡𝔯`. -/
noncomputable def dilogdr : DeRhamPeriods.{u, v, u} R K :=
  pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 2 1)

/-- The unipotent de Rham dilogarithm `Li₂^𝔲`, the image of `Li₂^𝔡𝔯` in the unipotent de Rham
periods, where the de Rham Lefschetz period with parameter `t` becomes `1`. -/
noncomputable def dilogu : Kummer.UnipotentPeriods R t :=
  Kummer.toUnipotent R t (dilogdr R li₁ li₂ ℓ t)

end Generators

section Entries

/-! ### The two formal period matrices

The relations attached to the inclusion `ofKummer` and to the projection `toLower` identify every
entry of the formal period matrix `P^𝔪 i j = [M, γᵢ, ωⱼ]^𝔪` and of the formal de Rham period
matrix `P^𝔡𝔯 k j = [M, ωₖ*, ωⱼ]^𝔡𝔯` except the top right ones, which are `Li₂^𝔪` and `Li₂^𝔡𝔯`. -/

variable (li₁ li₂ ℓ t : K)

theorem two_notMem_range_castSuccEmb :
    (2 : Fin 3) ∉ Set.range (Fin.castSuccEmb : Fin 2 ↪ Fin 3) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> exact absurd hi (by decide)

theorem zero_notMem_range_lowerIndex : (0 : Fin 3) ∉ Set.range lowerIndex := by
  rintro ⟨a, ha⟩
  exact Fin.succ_ne_zero _ ha

theorem pm_dilog_castSucc (i j : Fin 2) :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj (Fin.castSuccEmb i))
        (Pi.single (Fin.castSuccEmb j) 1) =
      pm (Kummer.kummer R li₁ t) (LinearMap.proj i) (Pi.single j 1) :=
  pm_blockIncl R (dilogMatrix li₁ li₂ ℓ t) ![![1, li₁], ![0, t]] Fin.castSuccEmb Fin.castSuccEmb
    (dilogMatrix_castSucc li₁ li₂ ℓ t) (dilogMatrix_of_notMem_castSucc li₁ li₂ ℓ t) i j

theorem pm_dilog_two_castSucc (j : Fin 2) :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single (Fin.castSuccEmb j) 1) = 0 :=
  pm_blockIncl_of_notMem R (dilogMatrix li₁ li₂ ℓ t) Fin.castSuccEmb Fin.castSuccEmb
    (dilogMatrix_of_notMem_castSucc li₁ li₂ ℓ t) 2 two_notMem_range_castSuccEmb j

theorem pm_dilog_lowerIndex (a b : Fin 2 × Fin 1) :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj (lowerIndex a)) (Pi.single (lowerIndex b) 1) =
      pm (ofMatrix R (lowerMatrix ℓ t)) (LinearMap.proj a) (Pi.single b 1) :=
  pm_blockProj R (dilogMatrix li₁ li₂ ℓ t) (lowerMatrix ℓ t) lowerIndex lowerIndex
    (dilogMatrix_lowerIndex li₁ li₂ ℓ t) (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t) a b

theorem pm_dilog_lowerIndex_zero (a : Fin 2 × Fin 1) :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj (lowerIndex a)) (Pi.single 0 1) = 0 :=
  pm_blockProj_of_notMem R (dilogMatrix li₁ li₂ ℓ t) lowerIndex lowerIndex
    (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t) a 0 zero_notMem_range_lowerIndex

/-- The formal periods of the Kronecker product block are products of formal periods of the
Kummer and Lefschetz realizations. -/
theorem pm_lowerMatrix (a b : Fin 2 × Fin 1) :
    pm (ofMatrix R (lowerMatrix ℓ t)) (LinearMap.proj a) (Pi.single b 1) =
      pm (Kummer.kummer R ℓ t) (LinearMap.proj a.1) (Pi.single b.1 1) *
        pm (Kummer.lefschetz R t) (LinearMap.proj a.2) (Pi.single b.2 1) :=
  (pm_ofMatrix_mul_pm_ofMatrix _ _ a.1 b.1 a.2 b.2).symm

theorem pdr_dilog_castSucc (l j : Fin 2) :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj (Fin.castSuccEmb l))
        (Pi.single (Fin.castSuccEmb j) 1) =
      pdr (Kummer.kummer R li₁ t) (LinearMap.proj l) (Pi.single j 1) :=
  pdr_blockIncl R (dilogMatrix li₁ li₂ ℓ t) ![![1, li₁], ![0, t]] Fin.castSuccEmb Fin.castSuccEmb
    (dilogMatrix_castSucc li₁ li₂ ℓ t) (dilogMatrix_of_notMem_castSucc li₁ li₂ ℓ t) l j

theorem pdr_dilog_two_castSucc (j : Fin 2) :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single (Fin.castSuccEmb j) 1) = 0 :=
  pdr_blockIncl_of_notMem R (dilogMatrix li₁ li₂ ℓ t) Fin.castSuccEmb Fin.castSuccEmb
    (dilogMatrix_of_notMem_castSucc li₁ li₂ ℓ t) 2 two_notMem_range_castSuccEmb j

theorem pdr_dilog_lowerIndex (a b : Fin 2 × Fin 1) :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj (lowerIndex a)) (Pi.single (lowerIndex b) 1) =
      pdr (ofMatrix R (lowerMatrix ℓ t)) (LinearMap.proj a) (Pi.single b 1) :=
  pdr_blockProj R (dilogMatrix li₁ li₂ ℓ t) (lowerMatrix ℓ t) lowerIndex lowerIndex
    (dilogMatrix_lowerIndex li₁ li₂ ℓ t) (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t) a b

theorem pdr_dilog_lowerIndex_zero (a : Fin 2 × Fin 1) :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj (lowerIndex a)) (Pi.single 0 1) = 0 :=
  pdr_blockProj_of_notMem R (dilogMatrix li₁ li₂ ℓ t) lowerIndex lowerIndex
    (dilogMatrix_lowerIndex_of_notMem li₁ li₂ ℓ t) a 0 zero_notMem_range_lowerIndex

/-- The formal de Rham periods of the Kronecker product block are products of formal de Rham
periods of the Kummer and Lefschetz realizations. -/
theorem pdr_lowerMatrix (a b : Fin 2 × Fin 1) :
    pdr (ofMatrix R (lowerMatrix ℓ t)) (LinearMap.proj a) (Pi.single b 1) =
      pdr (Kummer.kummer R ℓ t) (LinearMap.proj a.1) (Pi.single b.1 1) *
        pdr (Kummer.lefschetz R t) (LinearMap.proj a.2) (Pi.single b.2 1) :=
  (pdr_ofMatrix_mul_pdr_ofMatrix _ _ a.1 b.1 a.2 b.2).symm

/-! #### The formal period matrix -/

theorem pm_dilog_zero_zero :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 0 1) = 1 :=
  (pm_dilog_castSucc R li₁ li₂ ℓ t 0 0).trans
    ((Kummer.pm_kummer_zero_zero R li₁ t).trans (Kummer.onem_eq_one R K))

theorem pm_dilog_zero_one :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 1 1) = Kummer.logm R li₁ t :=
  pm_dilog_castSucc R li₁ li₂ ℓ t 0 1

theorem pm_dilog_zero_two :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 2 1) = dilogm R li₁ li₂ ℓ t :=
  rfl

theorem pm_dilog_one_zero :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 1) (Pi.single 0 1) = 0 :=
  (pm_dilog_castSucc R li₁ li₂ ℓ t 1 0).trans (Kummer.pm_kummer_one_zero R li₁ t)

theorem pm_dilog_one_one :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 1) (Pi.single 1 1) = Kummer.lefm R t :=
  (pm_dilog_castSucc R li₁ li₂ ℓ t 1 1).trans (Kummer.pm_kummer_one_one R li₁ t)

theorem pm_dilog_one_two :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 1) (Pi.single 2 1) =
      Kummer.logm R ℓ t * Kummer.lefm R t :=
  (pm_dilog_lowerIndex R li₁ li₂ ℓ t (0, 0) (1, 0)).trans (pm_lowerMatrix R ℓ t (0, 0) (1, 0))

theorem pm_dilog_two_zero :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single 0 1) = 0 :=
  pm_dilog_two_castSucc R li₁ li₂ ℓ t 0

theorem pm_dilog_two_one :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single 1 1) = 0 :=
  pm_dilog_two_castSucc R li₁ li₂ ℓ t 1

theorem pm_dilog_two_two :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single 2 1) = Kummer.lefm R t ^ 2 := by
  refine (pm_dilog_lowerIndex R li₁ li₂ ℓ t (1, 0) (1, 0)).trans
    ((pm_lowerMatrix R ℓ t (1, 0) (1, 0)).trans ?_)
  rw [sq]
  exact congrArg (· * Kummer.lefm R t) (Kummer.pm_kummer_one_one R ℓ t)

/-! #### The formal de Rham period matrix -/

theorem pdr_dilog_zero_zero :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 0 1) = 1 :=
  (pdr_dilog_castSucc R li₁ li₂ ℓ t 0 0).trans
    ((Kummer.pdr_kummer_zero_zero R li₁ t).trans (Kummer.onedr_eq_one R K))

theorem pdr_dilog_zero_one :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 1 1) = Kummer.logdr R li₁ t :=
  pdr_dilog_castSucc R li₁ li₂ ℓ t 0 1

theorem pdr_dilog_zero_two :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 0) (Pi.single 2 1) = dilogdr R li₁ li₂ ℓ t :=
  rfl

theorem pdr_dilog_one_zero :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 1) (Pi.single 0 1) = 0 :=
  (pdr_dilog_castSucc R li₁ li₂ ℓ t 1 0).trans (Kummer.pdr_kummer_one_zero R li₁ t)

theorem pdr_dilog_one_one :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 1) (Pi.single 1 1) = Kummer.lefdr R t :=
  (pdr_dilog_castSucc R li₁ li₂ ℓ t 1 1).trans (Kummer.pdr_kummer_one_one R li₁ t)

theorem pdr_dilog_one_two :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 1) (Pi.single 2 1) =
      Kummer.logdr R ℓ t * Kummer.lefdr R t :=
  (pdr_dilog_lowerIndex R li₁ li₂ ℓ t (0, 0) (1, 0)).trans (pdr_lowerMatrix R ℓ t (0, 0) (1, 0))

theorem pdr_dilog_two_zero :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single 0 1) = 0 :=
  pdr_dilog_two_castSucc R li₁ li₂ ℓ t 0

theorem pdr_dilog_two_one :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single 1 1) = 0 :=
  pdr_dilog_two_castSucc R li₁ li₂ ℓ t 1

theorem pdr_dilog_two_two :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj 2) (Pi.single 2 1) = Kummer.lefdr R t ^ 2 := by
  refine (pdr_dilog_lowerIndex R li₁ li₂ ℓ t (1, 0) (1, 0)).trans
    ((pdr_lowerMatrix R ℓ t (1, 0) (1, 0)).trans ?_)
  rw [sq]
  exact congrArg (· * Kummer.lefdr R t) (Kummer.pdr_kummer_one_one R ℓ t)

/-! #### The two matrices at once -/

/-- **The formal period matrix of the dilogarithm realization**:
`P^𝔪 = !![1, Li₁^𝔪, Li₂^𝔪; 0, 𝕃^𝔪, log^𝔪 * 𝕃^𝔪; 0, 0, (𝕃^𝔪)²]`. -/
theorem pm_dilog (i j : Fin 3) :
    pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj i) (Pi.single j 1) =
      ![![1, Kummer.logm R li₁ t, dilogm R li₁ li₂ ℓ t],
        ![0, Kummer.lefm R t, Kummer.logm R ℓ t * Kummer.lefm R t],
        ![0, 0, Kummer.lefm R t ^ 2]] i j := by
  fin_cases i <;> fin_cases j
  exacts [pm_dilog_zero_zero R li₁ li₂ ℓ t, pm_dilog_zero_one R li₁ li₂ ℓ t,
    pm_dilog_zero_two R li₁ li₂ ℓ t, pm_dilog_one_zero R li₁ li₂ ℓ t,
    pm_dilog_one_one R li₁ li₂ ℓ t, pm_dilog_one_two R li₁ li₂ ℓ t,
    pm_dilog_two_zero R li₁ li₂ ℓ t, pm_dilog_two_one R li₁ li₂ ℓ t,
    pm_dilog_two_two R li₁ li₂ ℓ t]

/-- **The formal de Rham period matrix of the dilogarithm realization**:
`P^𝔡𝔯 = !![1, Li₁^𝔡𝔯, Li₂^𝔡𝔯; 0, 𝕃^𝔡𝔯, log^𝔡𝔯 * 𝕃^𝔡𝔯; 0, 0, (𝕃^𝔡𝔯)²]`. -/
theorem pdr_dilog (k j : Fin 3) :
    pdr (dilog R li₁ li₂ ℓ t) (LinearMap.proj k) (Pi.single j 1) =
      ![![1, Kummer.logdr R li₁ t, dilogdr R li₁ li₂ ℓ t],
        ![0, Kummer.lefdr R t, Kummer.logdr R ℓ t * Kummer.lefdr R t],
        ![0, 0, Kummer.lefdr R t ^ 2]] k j := by
  fin_cases k <;> fin_cases j
  exacts [pdr_dilog_zero_zero R li₁ li₂ ℓ t, pdr_dilog_zero_one R li₁ li₂ ℓ t,
    pdr_dilog_zero_two R li₁ li₂ ℓ t, pdr_dilog_one_zero R li₁ li₂ ℓ t,
    pdr_dilog_one_one R li₁ li₂ ℓ t, pdr_dilog_one_two R li₁ li₂ ℓ t,
    pdr_dilog_two_zero R li₁ li₂ ℓ t, pdr_dilog_two_one R li₁ li₂ ℓ t,
    pdr_dilog_two_two R li₁ li₂ ℓ t]

end Entries

section Coaction

variable (li₁ li₂ ℓ t : K)

/-- **The coaction on the dilogarithm**:
`Δ Li₂^𝔪 = 1 ⊗ Li₂^𝔡𝔯 + Li₁^𝔪 ⊗ log^𝔡𝔯 * 𝕃^𝔡𝔯 + Li₂^𝔪 ⊗ (𝕃^𝔡𝔯)²`. It is the first row of the
matrix identity `Δ P^𝔪 = P^𝔪 ⊗ P^𝔡𝔯`, with the entries computed above. -/
theorem coaction_dilogm :
    coaction R K (dilogm R li₁ li₂ ℓ t) =
      1 ⊗ₜ[R] dilogdr R li₁ li₂ ℓ t +
        Kummer.logm R li₁ t ⊗ₜ[R] (Kummer.logdr R ℓ t * Kummer.lefdr R t) +
          dilogm R li₁ li₂ ℓ t ⊗ₜ[R] (Kummer.lefdr R t ^ 2) := by
  rw [← pm_dilog_zero_two, coaction_pm_ofMatrix, Fin.sum_univ_three, pm_dilog_zero_zero,
    pm_dilog_zero_one, pdr_dilog_zero_two, pdr_dilog_one_two, pdr_dilog_two_two]

/-- The coproduct of the de Rham dilogarithm:
`Δ Li₂^𝔡𝔯 = 1 ⊗ Li₂^𝔡𝔯 + Li₁^𝔡𝔯 ⊗ log^𝔡𝔯 * 𝕃^𝔡𝔯 + Li₂^𝔡𝔯 ⊗ (𝕃^𝔡𝔯)²`. -/
theorem comul_dilogdr :
    Coalgebra.comul (R := R) (dilogdr R li₁ li₂ ℓ t) =
      1 ⊗ₜ[R] dilogdr R li₁ li₂ ℓ t +
        Kummer.logdr R li₁ t ⊗ₜ[R] (Kummer.logdr R ℓ t * Kummer.lefdr R t) +
          dilogdr R li₁ li₂ ℓ t ⊗ₜ[R] (Kummer.lefdr R t ^ 2) := by
  rw [← pdr_dilog_zero_two, comul_pdr_ofMatrix, Fin.sum_univ_three, pdr_dilog_zero_zero,
    pdr_dilog_zero_one, pdr_dilog_one_two, pdr_dilog_two_two]

/-- The de Rham dilogarithm has counit zero, like every entry above the diagonal. -/
@[simp]
theorem counit_dilogdr : Coalgebra.counit (R := R) (dilogdr R li₁ li₂ ℓ t) = 0 := by
  simp [dilogdr]

end Coaction

section Periods

variable (li₁ li₂ ℓ t : K)

/-- **The period of the formal dilogarithm is `li₂`.** -/
@[simp]
theorem per_dilogm : per R K (dilogm R li₁ li₂ ℓ t) = li₂ := by
  simp [dilogm]

/-- The periods of the entries of the formal period matrix are the entries of the period
matrix. -/
theorem per_pm_dilog (i j : Fin 3) :
    per R K (pm (dilog R li₁ li₂ ℓ t) (LinearMap.proj i) (Pi.single j 1)) =
      dilogMatrix li₁ li₂ ℓ t i j :=
  per_pm_ofMatrix _ i j

/-- The period of the entry `log^𝔪 * 𝕃^𝔪` is `ℓ * t`, the entry `t * ℓ` of the period matrix. -/
theorem per_logm_mul_lefm : per R K (Kummer.logm R ℓ t * Kummer.lefm R t) = ℓ * t := by
  simp

/-- The period of the entry `(𝕃^𝔪)²` is `t ^ 2`. -/
theorem per_lefm_sq : per R K (Kummer.lefm R t ^ 2) = t ^ 2 := by
  simp

/-- **Twisting the period comparison by a point `d` of the de Rham side** changes the period of
the dilogarithm from `li₂` to `d (Li₂^𝔡𝔯) + li₁ * d (log^𝔡𝔯 * 𝕃^𝔡𝔯) + li₂ * d ((𝕃^𝔡𝔯)²)`. -/
theorem per_comp_dilogm (d : Comparison (deRhamFibre.{u, v, u} R K) (deRhamFibre R K) K) :
    ((comparison R K).comp d).per (dilogm R li₁ li₂ ℓ t) =
      d.per (dilogdr R li₁ li₂ ℓ t) + li₁ * d.per (Kummer.logdr R ℓ t * Kummer.lefdr R t) +
        li₂ * d.per (Kummer.lefdr R t ^ 2) := by
  rw [per_comp_apply, coaction_dilogm]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply, per_one, per_dilogm,
    Kummer.per_logm, one_mul]

end Periods

section Unipotent

variable (li₁ li₂ ℓ t : K)

/-- **The unipotent coaction on the dilogarithm**:
`Δ Li₂^𝔪 = 1 ⊗ Li₂^𝔲 + Li₁^𝔪 ⊗ log^𝔲 + Li₂^𝔪 ⊗ 1`. This is the formula
`Δ Li₂ = 1 ⊗ Li₂ + Li₁ ⊗ log + Li₂ ⊗ 1` of the physics literature. -/
theorem unipotentCoaction_dilogm :
    Kummer.unipotentCoaction R t (dilogm R li₁ li₂ ℓ t) =
      1 ⊗ₜ[R] dilogu R li₁ li₂ ℓ t + Kummer.logm R li₁ t ⊗ₜ[R] Kummer.logu R ℓ t +
        dilogm R li₁ li₂ ℓ t ⊗ₜ[R] 1 := by
  rw [Kummer.unipotentCoaction, AlgHom.comp_apply, coactionAlgHom_apply, coaction_dilogm]
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_pow,
    Kummer.toUnipotent_lefdr, one_pow, mul_one]
  rfl

end Unipotent

section Rogers

/-! ### The product `Li₁^𝔪 * log^𝔪` and the Rogers combination -/

variable (li₁ li₂ ℓ t : K)

/-- **The coaction on the product of the two logarithms**, from the multiplicativity of the
coaction:
`Δ (Li₁^𝔪 * log^𝔪) = 1 ⊗ Li₁^𝔡𝔯 * log^𝔡𝔯 + Li₁^𝔪 ⊗ log^𝔡𝔯 * 𝕃^𝔡𝔯 + log^𝔪 ⊗ Li₁^𝔡𝔯 * 𝕃^𝔡𝔯
  + Li₁^𝔪 * log^𝔪 ⊗ (𝕃^𝔡𝔯)²`. -/
theorem coaction_logm_mul_logm :
    coaction R K (Kummer.logm R li₁ t * Kummer.logm R ℓ t) =
      1 ⊗ₜ[R] (Kummer.logdr R li₁ t * Kummer.logdr R ℓ t) +
        Kummer.logm R li₁ t ⊗ₜ[R] (Kummer.logdr R ℓ t * Kummer.lefdr R t) +
          Kummer.logm R ℓ t ⊗ₜ[R] (Kummer.logdr R li₁ t * Kummer.lefdr R t) +
            (Kummer.logm R li₁ t * Kummer.logm R ℓ t) ⊗ₜ[R] (Kummer.lefdr R t ^ 2) := by
  rw [coaction_mul, Kummer.coaction_logm_one, Kummer.coaction_logm_one]
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [mul_comm (Kummer.lefdr R t) (Kummer.logdr R ℓ t), sq]
  abel

/-- **The coaction on twice the Rogers dilogarithm** `2 • Li₂^𝔪 - Li₁^𝔪 * log^𝔪`: the terms
`Li₁^𝔪 ⊗ log^𝔡𝔯 * 𝕃^𝔡𝔯` of `2 • Δ Li₂^𝔪` and of `Δ (Li₁^𝔪 * log^𝔪)` partly cancel, and what
remains in the middle is antisymmetric in the two logarithms:
`Δ x = 1 ⊗ (2 • Li₂^𝔡𝔯 - Li₁^𝔡𝔯 * log^𝔡𝔯)
  + (Li₁^𝔪 ⊗ log^𝔡𝔯 * 𝕃^𝔡𝔯 - log^𝔪 ⊗ Li₁^𝔡𝔯 * 𝕃^𝔡𝔯) + x ⊗ (𝕃^𝔡𝔯)²`. -/
theorem coaction_two_dilogm_sub :
    coaction R K (2 • dilogm R li₁ li₂ ℓ t - Kummer.logm R li₁ t * Kummer.logm R ℓ t) =
      1 ⊗ₜ[R] (2 • dilogdr R li₁ li₂ ℓ t - Kummer.logdr R li₁ t * Kummer.logdr R ℓ t) +
        (Kummer.logm R li₁ t ⊗ₜ[R] (Kummer.logdr R ℓ t * Kummer.lefdr R t) -
          Kummer.logm R ℓ t ⊗ₜ[R] (Kummer.logdr R li₁ t * Kummer.lefdr R t)) +
        (2 • dilogm R li₁ li₂ ℓ t - Kummer.logm R li₁ t * Kummer.logm R ℓ t) ⊗ₜ[R]
          (Kummer.lefdr R t ^ 2) := by
  rw [map_sub, map_nsmul, coaction_dilogm, coaction_logm_mul_logm]
  simp only [two_nsmul, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul]
  abel

/-- **The unipotent coaction on twice the Rogers dilogarithm**:
`Δ x = 1 ⊗ (2 • Li₂^𝔲 - Li₁^𝔲 * log^𝔲) + (Li₁^𝔪 ⊗ log^𝔲 - log^𝔪 ⊗ Li₁^𝔲) + x ⊗ 1` for
`x = 2 • Li₂^𝔪 - Li₁^𝔪 * log^𝔪`. The middle term is the antisymmetric tensor `Li₁ ∧ log`. -/
theorem unipotentCoaction_two_dilogm_sub :
    Kummer.unipotentCoaction R t
        (2 • dilogm R li₁ li₂ ℓ t - Kummer.logm R li₁ t * Kummer.logm R ℓ t) =
      1 ⊗ₜ[R] (2 • dilogu R li₁ li₂ ℓ t - Kummer.logu R li₁ t * Kummer.logu R ℓ t) +
        (Kummer.logm R li₁ t ⊗ₜ[R] Kummer.logu R ℓ t -
          Kummer.logm R ℓ t ⊗ₜ[R] Kummer.logu R li₁ t) +
        (2 • dilogm R li₁ li₂ ℓ t - Kummer.logm R li₁ t * Kummer.logm R ℓ t) ⊗ₜ[R] 1 := by
  rw [Kummer.unipotentCoaction, AlgHom.comp_apply, coactionAlgHom_apply,
    coaction_two_dilogm_sub]
  simp only [map_add, map_sub, map_nsmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_mul, map_pow, Kummer.toUnipotent_lefdr, one_pow, mul_one]
  rfl

end Rogers

end Dilog

end MotivicCoaction
