/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.Symbol
public import MotivicCoaction.Shuffle.Hopf

/-!
# The symbol is compatible with the coproducts

Let `L : S → S → ShuffleAlgebra R X` be a letter map whose values are linear combinations of
one-letter words, and let `𝒮 = IteratedIntegral.symbol R L` be the symbol of formal iterated
integrals of `MotivicCoaction.Iterated.Symbol`. This file proves

`(𝒮 ⊗ 𝒮) ∘ Δ = Δ ∘ 𝒮`,

where on the left `Δ` is Goncharov's coproduct on formal iterated integrals and on the right it
is the deconcatenation coproduct of the shuffle algebra, together with the compatibility with
the counits. So the symbol is a homomorphism of bialgebras. On a generator the statement reads

`Δ (𝒮 𝕀(a; w; b)) = ∑ 𝒮 𝕀(a; U; b) ⊗ ∏ 𝒮 𝕀(gap)`,

the sum being over the subwords `U` of `w` and the product, a shuffle product, over the gaps of
`U` in `w`. The hypothesis on `L` cannot be dropped: the letters have to be primitive for the
deconcatenation coproduct, which fails for instance if `L` is constant equal to `1`.

## The proof

Both sides are homomorphisms of algebras, so it is enough to compare them on a generator
`𝕀(a; w; b)`, and this is done by induction on the length of `w`. The tool is the linear map
`ShuffleAlgebra.splitLast`, which sends a nonempty word `v x` to `v ⊗ x` and the empty word to
`0`. It has three properties.

* It is a derivation for the shuffle product (`ShuffleAlgebra.splitLast_mul`), because the last
  letter of a shuffle of two words is the last letter of one of them. This is the recursion
  `p a * q b = (p * q b) a + (p a * q) b` of `ShuffleAlgebra.snoc_mul_snoc`.
* It is compatible with deconcatenation, `(id ⊗ splitLast) ∘ Δ = (Δ ⊗ id) ∘ splitLast` up to
  the associator (`ShuffleAlgebra.lTensor_splitLast_comul`).
* An element `T` of the tensor square of the shuffle algebra is determined by `(id ⊗ ε) T` and
  `(id ⊗ splitLast) T` (`ShuffleAlgebra.eq_of_lTensor_splitLast`).

Goncharov's recursion says that `splitLast (𝒮 𝕀(a; w; b))` is the sum over the letters `aᵢ` of
`w` of `𝒮 𝕀(a; w without aᵢ; b) ⊗ (L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ)` (`splitLast_symbolI`). Applying
`id ⊗ splitLast` to `Δ (𝒮 𝕀(a; w; b))` therefore gives the sum of
`Δ (𝒮 𝕀(a; w without aᵢ; b)) ⊗ (L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ)`, to which the induction hypothesis
applies. Applying it to `(𝒮 ⊗ 𝒮) (Δ 𝕀(a; w; b))` gives the same sum, by the key identity
`lTensor_splitLast_symbolGapSum`: by the Leibniz rule the last letter of the product over the gaps
comes from one gap, and the letter `L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ` of a letter `aᵢ` of a gap, computed in
that gap, is the one computed in the whole word, because the end points of a gap are its
neighbours in `a :: w ++ [b]`. Removing `aᵢ` from its gap and summing over the subwords `U` that
do not contain `aᵢ` is summing over the subwords of `w without aᵢ`. The key identity is proved by
induction along the word, following the recursion of the gap sum, for gap sums whose first gap
is preceded by given letters (`symbolGapSum`). Finally both sides have image `𝒮 𝕀(a; w; b)`
under `id ⊗ ε`, which keeps only the term of the full subword.

## Main definitions

* `MotivicCoaction.ShuffleAlgebra.splitLast`: splitting off the last letter of a word.
* `MotivicCoaction.IteratedIntegral.symbolGapSum`: the gap sum of Goncharov's coproduct with the
  symbol applied to both factors, with a first gap preceded by given letters.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.splitLast_mul`: the Leibniz rule for `splitLast`.
* `MotivicCoaction.ShuffleAlgebra.lTensor_splitLast_comul`: `splitLast` and deconcatenation.
* `MotivicCoaction.IteratedIntegral.lTensor_splitLast_symbolGapSum`: the key identity.
* `MotivicCoaction.IteratedIntegral.comul_symbolI`: the compatibility on generators.
* `MotivicCoaction.IteratedIntegral.map_symbol_comp_comulAlgHom`,
  `MotivicCoaction.IteratedIntegral.comul_symbol`: `(𝒮 ⊗ 𝒮) ∘ Δ = Δ ∘ 𝒮`.
* `MotivicCoaction.IteratedIntegral.counit_symbol`: `ε ∘ 𝒮 = ε`.
-/

@[expose] public section

open scoped TensorProduct

open Coalgebra

namespace MotivicCoaction

namespace ShuffleAlgebra

section SplitLast

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- Concatenation with a one-letter word appends that letter. -/
theorem concat_of_singleton (p : ShuffleAlgebra R X) (a : X) : concat p (of R [a]) = snoc a p := by
  induction p using induction_on with
  | of u => rw [concat_of_of, snoc_of]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add]
  | smul r p h => rw [map_smul, LinearMap.smul_apply, h, map_smul]

theorem snoc_one' (a : X) : snoc a (1 : ShuffleAlgebra R X) = of R [a] := by
  rw [← of_nil, snoc_of, List.nil_append]

/-- The counit vanishes on every element whose words all end with the letter `a`. -/
theorem counit_snoc (a : X) (p : ShuffleAlgebra R X) : counit (R := R) (snoc a p) = 0 := by
  induction p using induction_on with
  | of u => rw [snoc_of, counit_eq_coeff_nil, coeff_of_ne (by simp)]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | smul r p h => rw [map_smul, map_smul, h, smul_zero]

/-- The deconcatenation coproduct of an element with a letter appended: the cuts of `w a` are the
cuts of `w` with `a` appended to the suffix, and the cut with empty suffix. -/
theorem comul_snoc (a : X) (p : ShuffleAlgebra R X) :
    comul (snoc a p) = (snoc a).lTensor (ShuffleAlgebra R X) (comul p) + snoc a p ⊗ₜ[R] 1 := by
  induction p using induction_on with
  | of u =>
    induction u with
    | nil =>
      rw [of_nil, snoc_one', comul_of_singleton, comul_one, LinearMap.lTensor_tmul, snoc_one']
    | cons c u ih =>
      rw [snoc_of, List.cons_append, comul_of_cons, ← snoc_of, ih, comul_of_cons]
      simp only [map_add, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, lTensor_rTensor_comm,
        snoc_of, cons_of, List.cons_append]
      abel
  | add p q hp hq =>
    simp only [map_add, hp, hq, TensorProduct.add_tmul]
    abel
  | smul r p h => simp only [map_smul, h, TensorProduct.smul_tmul', smul_add]

/-- Splitting off the last letter of a word: the linear map from the shuffle algebra to its
tensor square that sends a nonempty word `w a` to `w ⊗ a` and the empty word to `0`. It keeps
the term of the deconcatenation coproduct of a word whose right factor is a single letter, and it
is a derivation for the shuffle product (`ShuffleAlgebra.splitLast_mul`). -/
noncomputable def splitLast :
    ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X :=
  lift fun w => match w.reverse with
    | [] => 0
    | a :: v => of R v.reverse ⊗ₜ[R] of R [a]

@[simp]
theorem splitLast_one : splitLast (1 : ShuffleAlgebra R X) = 0 := by
  rw [← of_nil, splitLast, lift_of, List.reverse_nil]

/-- Splitting off the last letter of an element whose words all end with `a`. -/
@[simp]
theorem splitLast_snoc (a : X) (p : ShuffleAlgebra R X) :
    splitLast (snoc a p) = p ⊗ₜ[R] of R [a] := by
  induction p using induction_on with
  | of u =>
    rw [snoc_of, splitLast, lift_of, List.reverse_concat]
    dsimp only
    rw [List.reverse_reverse]
  | add p q hp hq => rw [map_add, map_add, hp, hq, TensorProduct.add_tmul]
  | smul r p h => rw [map_smul, map_smul, h, TensorProduct.smul_tmul']

theorem splitLast_of_mul_of (u v : List X) :
    splitLast (of R u * of R v) =
      splitLast (of R u) * (of R v ⊗ₜ[R] 1) + (of R u ⊗ₜ[R] 1) * splitLast (of R v) := by
  rcases List.eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩
  · rw [of_nil, one_mul, splitLast_one, zero_mul, zero_add, ← Algebra.TensorProduct.one_def,
      one_mul]
  rcases List.eq_nil_or_concat v with rfl | ⟨v, b, rfl⟩
  · rw [of_nil, mul_one, splitLast_one, mul_zero, add_zero, ← Algebra.TensorProduct.one_def,
      mul_one]
  rw [List.concat_eq_append, List.concat_eq_append, ← snoc_of, ← snoc_of, snoc_mul_snoc, map_add,
    splitLast_snoc, splitLast_snoc, splitLast_snoc, splitLast_snoc,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- **Leibniz rule.** Splitting off the last letter is a derivation for the shuffle product: the
last letter of a shuffle of two words is the last letter of one of them. -/
theorem splitLast_mul (p q : ShuffleAlgebra R X) :
    splitLast (p * q) = splitLast p * (q ⊗ₜ[R] 1) + (p ⊗ₜ[R] 1) * splitLast q := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v => exact splitLast_of_mul_of u v
    | add q₁ q₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂, TensorProduct.add_tmul]
      abel
    | smul r q h =>
      simp only [mul_smul_comm, map_smul, h, ← TensorProduct.smul_tmul', smul_add]
  | add p₁ p₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂, TensorProduct.add_tmul]
    abel
  | smul r p h =>
    simp only [smul_mul_assoc, map_smul, h, ← TensorProduct.smul_tmul', smul_add]

/-- Splitting off the last letter of the suffix of a cut is the same as cutting the word left
after the last letter has been split off: `(id ⊗ splitLast) ∘ Δ = (Δ ⊗ id) ∘ splitLast`, up to
the associator. -/
theorem lTensor_splitLast_comul (p : ShuffleAlgebra R X) :
    splitLast.lTensor (ShuffleAlgebra R X) (comul p) =
      TensorProduct.assoc R _ _ _ (comul.rTensor (ShuffleAlgebra R X) (splitLast p)) := by
  induction p using induction_on with
  | of w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
    · rw [of_nil, comul_one, LinearMap.lTensor_tmul, splitLast_one, TensorProduct.tmul_zero,
        map_zero, map_zero]
    rw [List.concat_eq_append, ← snoc_of, comul_snoc, map_add, LinearMap.lTensor_tmul,
      splitLast_one, TensorProduct.tmul_zero, add_zero, splitLast_snoc, LinearMap.rTensor_tmul,
      ← LinearMap.lTensor_comp_apply]
    generalize comul (R := R) (of R u) = t
    induction t with
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, LinearMap.comp_apply, splitLast_snoc,
        TensorProduct.assoc_tmul]
    | add t₁ t₂ h₁ h₂ => rw [map_add, h₁, h₂, TensorProduct.add_tmul, map_add]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, map_add]
  | smul r p h => rw [map_smul, map_smul, h, map_smul, map_smul, map_smul]

/-- Every element is the concatenation of what `splitLast` returns, plus its counit times the
empty word. -/
theorem lift_concat_splitLast_add (p : ShuffleAlgebra R X) :
    TensorProduct.lift concat (splitLast p) + counit (R := R) p • (1 : ShuffleAlgebra R X) = p := by
  induction p using induction_on with
  | of w =>
    rcases List.eq_nil_or_concat w with rfl | ⟨u, a, rfl⟩
    · rw [of_nil, splitLast_one, map_zero, zero_add, counit_one, one_smul]
    rw [List.concat_eq_append, ← snoc_of, splitLast_snoc, counit_snoc, zero_smul, add_zero,
      TensorProduct.lift.tmul, concat_of_singleton]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_smul]
    conv_rhs => rw [← hp, ← hq]
    abel
  | smul r p h =>
    rw [map_smul, map_smul, map_smul, smul_eq_mul, mul_smul, ← smul_add, h]

/-- An element of the tensor square of the shuffle algebra is determined by the counit and the
splitting of the last letter applied to its right factor. -/
theorem eq_of_lTensor_splitLast {T T' : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X}
    (h₁ : counit.lTensor (ShuffleAlgebra R X) T = counit.lTensor (ShuffleAlgebra R X) T')
    (h₂ : splitLast.lTensor (ShuffleAlgebra R X) T = splitLast.lTensor (ShuffleAlgebra R X) T') :
    T = T' := by
  have key : ∀ t : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X,
      (TensorProduct.lift concat).lTensor (ShuffleAlgebra R X)
          (splitLast.lTensor (ShuffleAlgebra R X) t) +
        (Algebra.linearMap R (ShuffleAlgebra R X)).lTensor (ShuffleAlgebra R X)
          (counit.lTensor (ShuffleAlgebra R X) t) = t := by
    intro t
    induction t with
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.tmul_add, lift_concat_splitLast_add]
    | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, map_add]
      conv_rhs => rw [← h₁, ← h₂]
      abel
  rw [← key T, ← key T', h₁, h₂]

/-- Splitting off the last letter of a concatenation with a linear combination of one-letter
words. -/
theorem splitLast_concat_of_mem_span (p ℓ : ShuffleAlgebra R X)
    (hℓ : ℓ ∈ Submodule.span R (Set.range fun c : X => of R [c])) :
    splitLast (concat p ℓ) = p ⊗ₜ[R] ℓ := by
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    rw [concat_of_singleton, splitLast_snoc]
  | zero => rw [map_zero, map_zero, TensorProduct.tmul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, TensorProduct.tmul_add]
  | smul r x _ hx => rw [map_smul, map_smul, hx, TensorProduct.tmul_smul]

/-- The counit vanishes on a concatenation with a linear combination of one-letter words. -/
theorem counit_concat_of_mem_span (p ℓ : ShuffleAlgebra R X)
    (hℓ : ℓ ∈ Submodule.span R (Set.range fun c : X => of R [c])) :
    counit (R := R) (concat p ℓ) = 0 := by
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    rw [concat_of_singleton, counit_snoc]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, map_smul, hx, smul_zero]

/-- The bilinear map `(T, ℓ) ↦ T ⊗ ℓ` from the tensor square of the shuffle algebra and the
shuffle algebra to the threefold tensor product, bracketed on the right. -/
noncomputable def tmulAssoc :
    ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X →ₗ[R]
      ShuffleAlgebra R X ⊗[R] (ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :=
  (TensorProduct.mk R _ _).compr₂ (TensorProduct.assoc R _ _ _).toLinearMap

theorem tmulAssoc_tmul (m n ℓ : ShuffleAlgebra R X) :
    tmulAssoc (m ⊗ₜ[R] n) ℓ = m ⊗ₜ[R] (n ⊗ₜ[R] ℓ) := by
  rw [tmulAssoc, LinearMap.compr₂_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul]

/-- The linear map `m ⊗ n ↦ m ⊗ (n ⊗ 1)` from the tensor square of the shuffle algebra to the
threefold tensor product. -/
noncomputable def tmulOne :
    ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X →ₗ[R]
      ShuffleAlgebra R X ⊗[R] (ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :=
  ((TensorProduct.mk R _ _).flip 1).lTensor _

theorem tmulOne_tmul (m n : ShuffleAlgebra R X) :
    tmulOne (m ⊗ₜ[R] n) = m ⊗ₜ[R] (n ⊗ₜ[R] (1 : ShuffleAlgebra R X)) := rfl

/-- The Leibniz rule for `splitLast` applied to the right factor of the tensor square. -/
theorem lTensor_splitLast_mul (T₁ T₂ : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :
    splitLast.lTensor (ShuffleAlgebra R X) (T₁ * T₂) =
      splitLast.lTensor (ShuffleAlgebra R X) T₁ * tmulOne T₂ +
        tmulOne T₁ * splitLast.lTensor (ShuffleAlgebra R X) T₂ := by
  induction T₁ with
  | tmul m n =>
    induction T₂ with
    | tmul m' n' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, splitLast_mul,
        LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tmulOne_tmul, tmulOne_tmul,
        TensorProduct.tmul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
    | add T₂ T₃ h₂ h₃ =>
      rw [mul_add, map_add, h₂, h₃, map_add, map_add, mul_add, mul_add]
      abel
  | add T₁ T₃ h₁ h₃ =>
    rw [add_mul, map_add, h₁, h₃, map_add, map_add, add_mul, add_mul]
    abel

theorem tmulOne_mul_tmulAssoc (t T : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X)
    (ℓ : ShuffleAlgebra R X) : tmulOne t * tmulAssoc T ℓ = tmulAssoc (t * T) ℓ := by
  induction t with
  | tmul m n =>
    induction T with
    | tmul m' n' =>
      rw [tmulOne_tmul, tmulAssoc_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.tmul_mul_tmul,
        tmulAssoc_tmul]
    | add T₁ T₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, mul_add, h₁, h₂, mul_add, map_add,
        LinearMap.add_apply]
  | add t₁ t₂ h₁ h₂ => rw [map_add, add_mul, h₁, h₂, add_mul, map_add, LinearMap.add_apply]

theorem one_tmul_tmul_mul_tmulOne (q ℓ : ShuffleAlgebra R X)
    (Y : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :
    ((1 : ShuffleAlgebra R X) ⊗ₜ[R] (q ⊗ₜ[R] ℓ)) * tmulOne Y =
      tmulAssoc (((1 : ShuffleAlgebra R X) ⊗ₜ[R] q) * Y) ℓ := by
  induction Y with
  | tmul m n =>
    rw [tmulOne_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, Algebra.TensorProduct.tmul_mul_tmul, tmulAssoc_tmul]
  | add Y₁ Y₂ h₁ h₂ => rw [map_add, mul_add, h₁, h₂, mul_add, map_add, LinearMap.add_apply]

end SplitLast

end ShuffleAlgebra

namespace IteratedIntegral

open ShuffleAlgebra

section DiffSum

variable {R : Type*} [CommRing R] {S : Type*} {X : Type*}
  {M : Type*} [AddCommMonoid M] [Module R M] {P : Type*} [AddCommMonoid P] [Module R P]
  {M' : Type*} [AddCommMonoid M'] [Module R M'] {P' : Type*} [AddCommMonoid P'] [Module R P']
  (L : S → S → ShuffleAlgebra R X)

/-- A linear map can be moved inside `diffSum` if it is compatible with the two bilinear maps on
the elements `L y x - L z x` that occur. -/
theorem map_diffSum (β : M →ₗ[R] ShuffleAlgebra R X →ₗ[R] P)
    (β' : M' →ₗ[R] ShuffleAlgebra R X →ₗ[R] P') (φ : P →ₗ[R] P') (F : List S → M)
    (G : List S → M') (h : ∀ u x y z, φ (β (F u) (L y x - L z x)) = β' (G u) (L y x - L z x))
    (l : S) (w : List S) (b : S) :
    φ (diffSum β L F l w b) = diffSum β' L G l w b := by
  induction w generalizing F G l with
  | nil => rw [diffSum_nil, diffSum_nil, map_zero]
  | cons x w ih =>
    rw [diffSum_cons, diffSum_cons, map_add, h,
      ih (fun u => F (x :: u)) (fun u => G (x :: u)) (fun u => h (x :: u))]

/-- `diffSum` is additive in the function `F`. -/
theorem diffSum_add (β : M →ₗ[R] ShuffleAlgebra R X →ₗ[R] P) (F G : List S → M) (l : S)
    (w : List S) (b : S) :
    diffSum β L (fun u => F u + G u) l w b = diffSum β L F l w b + diffSum β L G l w b := by
  induction w generalizing F G l with
  | nil => rw [diffSum_nil, diffSum_nil, diffSum_nil, add_zero]
  | cons x w ih =>
    rw [diffSum_cons, diffSum_cons, diffSum_cons, map_add, LinearMap.add_apply,
      ih (fun u => F (x :: u)) (fun u => G (x :: u))]
    abel

/-- `diffSum` over a word with a letter appended: the terms of the letters of `p`, whose right
neighbour at the end is now `x`, and the term of `x`. -/
theorem diffSum_append_singleton (β : M →ₗ[R] ShuffleAlgebra R X →ₗ[R] P) (F : List S → M)
    (l : S) (p : List S) (x b : S) :
    diffSum β L F l (p ++ [x]) b =
      diffSum β L (fun u => F (u ++ [x])) l p x + β (F p) (L b x - L (p.getLastD l) x) := by
  induction p generalizing F l with
  | nil => rw [List.nil_append, diffSum_singleton, diffSum_nil, zero_add, List.getLastD_nil]
  | cons y p ih =>
    have e : (p ++ [x]).headD b = p.headD x := by cases p <;> rfl
    rw [List.cons_append, diffSum_cons, diffSum_cons, ih, List.getLastD_cons, add_assoc, e]
    rfl

end DiffSum

section Symbol

variable {R : Type*} [CommRing R] {S : Type*} {X : Type*} (L : S → S → ShuffleAlgebra R X)

/-- If the letters are linear combinations of one-letter words, splitting off the last letter of
the symbol of `𝕀(c; p; r)` gives the terms of Goncharov's recursion, with the letter of degree
one split off into the right factor. -/
theorem splitLast_symbolI (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (c : S) (p : List S) (r : S) :
    splitLast (symbolI R L c p r) =
      diffSum (TensorProduct.mk R _ _) L (fun u => symbolI R L c u r) c p r := by
  cases p with
  | nil => rw [symbolI_nil, splitLast_one, diffSum_nil]
  | cons x p =>
    rw [symbolI_cons]
    exact map_diffSum L concat (TensorProduct.mk R _ _) splitLast _ _
      (fun _ x y z => splitLast_concat_of_mem_span _ _ (Submodule.sub_mem _ (hL y x) (hL z x)))
      c (x :: p) r

theorem counit_diffSum (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (F : List S → ShuffleAlgebra R X) (l : S) (w : List S) (b : S) :
    counit (R := R) (diffSum concat L F l w b) = 0 := by
  induction w generalizing F l with
  | nil => rw [diffSum_nil, map_zero]
  | cons x w ih =>
    rw [diffSum_cons, map_add, ih,
      counit_concat_of_mem_span _ _ (Submodule.sub_mem _ (hL _ x) (hL l x)), add_zero]

/-- If the letters are linear combinations of one-letter words, the counit vanishes on the
symbols of the formal iterated integrals of nonempty words. -/
theorem counit_symbolI_cons
    (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (c x : S) (g : List S) (r : S) : counit (R := R) (symbolI R L c (x :: g) r) = 0 := by
  rw [symbolI_cons, counit_diffSum L hL]

variable (b : S)

/-- The gap sum of Goncharov's coproduct with the symbol applied to both tensor factors, with an
arbitrary function `f` of the selected subword, and with a first gap that starts at the point `c`
and is preceded by the letters `p`. For `f U = 𝒮 𝕀(a; U; b)`, `c = a` and `p = []` it is the
image of `Δ 𝕀(a; w; b)` under `𝒮 ⊗ 𝒮`. -/
noncomputable def symbolGapSum (f : List S → ShuffleAlgebra R X) (c : S) (p w : List S) :
    ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X :=
  gapSum R (fun l g r => symbolI R L l g r) b f (fun g r => symbolI R L c (p ++ g) r) w

theorem symbolGapSum_nil (f : List S → ShuffleAlgebra R X) (c : S) (p : List S) :
    symbolGapSum L b f c p [] = f [] ⊗ₜ[R] symbolI R L c p b := by
  rw [symbolGapSum, gapSum_nil, List.append_nil]

/-- The recursion for `symbolGapSum`: the first letter is either added to the first gap or
selected, in which case it closes the first gap. -/
theorem symbolGapSum_cons (f : List S → ShuffleAlgebra R X) (c : S) (p : List S) (x : S)
    (w : List S) :
    symbolGapSum L b f c p (x :: w) =
      symbolGapSum L b f c (p ++ [x]) w +
        ((1 : ShuffleAlgebra R X) ⊗ₜ[R] symbolI R L c p x) *
          symbolGapSum L b (fun U => f (x :: U)) x [] w := by
  simp only [symbolGapSum, gapSum_cons, List.append_nil, List.append_assoc, List.singleton_append,
    List.nil_append]

theorem diffSum_one_tmul_mul
    (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (c : S) (p : List S) (x : S) (Y : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) :
    diffSum tmulAssoc L (fun p' => ((1 : ShuffleAlgebra R X) ⊗ₜ[R] symbolI R L c p' x) * Y) c p x =
      ((1 : ShuffleAlgebra R X) ⊗ₜ[R] splitLast (symbolI R L c p x)) * tmulOne Y := by
  rw [splitLast_symbolI L hL]
  exact (map_diffSum L (TensorProduct.mk R _ _) tmulAssoc
    ((LinearMap.mulRight R (tmulOne Y)).comp (TensorProduct.mk R _ _ 1)) _ _
    (fun _ _ _ _ => one_tmul_tmul_mul_tmulOne _ _ Y) c p x).symm

theorem diffSum_mul_left (t : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X)
    (Z : List S → ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X) (l : S) (w : List S) :
    diffSum tmulAssoc L (fun u => t * Z u) l w b = tmulOne t * diffSum tmulAssoc L Z l w b :=
  (map_diffSum L tmulAssoc tmulAssoc (LinearMap.mulLeft R (tmulOne t)) Z _
    (fun u _ _ _ => tmulOne_mul_tmulAssoc t (Z u) _) l w b).symm

/-- **The key identity.** Splitting off the last letter of the right factor of the gap sum gives
the terms of Goncharov's recursion for the letters of the first gap that precede `w` (the
letters of `p`) and for the letters of `w`. The proof is an induction along `w` that follows the
recursion of the gap sum, with the Leibniz rule for `splitLast` for the product of the gaps. -/
theorem lTensor_splitLast_symbolGapSum
    (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (f : List S → ShuffleAlgebra R X) (c : S) (p w : List S) :
    splitLast.lTensor (ShuffleAlgebra R X) (symbolGapSum L b f c p w) =
      diffSum tmulAssoc L (fun p' => symbolGapSum L b f c p' w) c p (w.headD b) +
        diffSum tmulAssoc L (fun w' => symbolGapSum L b f c p w') (p.getLastD c) w b := by
  induction w generalizing f c p with
  | nil =>
    rw [symbolGapSum_nil, LinearMap.lTensor_tmul, splitLast_symbolI L hL, diffSum_nil, add_zero,
      List.headD_nil]
    simp only [symbolGapSum_nil]
    exact map_diffSum L (TensorProduct.mk R _ _) tmulAssoc (TensorProduct.mk R _ _ (f [])) _ _
      (fun _ _ _ _ => (tmulAssoc_tmul _ _ _).symm) c p b
  | cons x w ih =>
    rw [symbolGapSum_cons, map_add, lTensor_splitLast_mul, LinearMap.lTensor_tmul, ih, ih,
      diffSum_nil, zero_add, List.getLastD_nil, List.getLastD_concat, List.headD_cons,
      diffSum_append_singleton, diffSum_cons]
    simp only [symbolGapSum_cons]
    rw [diffSum_add, diffSum_add, diffSum_one_tmul_mul L hL, diffSum_mul_left L b]
    abel

/-- Applying the counit to the right factor of the gap sum of the symbol leaves the term of the
full subword. -/
theorem lTensor_counit_symbolGapSum
    (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (f : List S → ShuffleAlgebra R X) (c : S) (w : List S) :
    counit.lTensor (ShuffleAlgebra R X) (symbolGapSum L b f c [] w) = f w ⊗ₜ[R] (1 : R) := by
  have e : ∀ T : ShuffleAlgebra R X ⊗[R] ShuffleAlgebra R X,
      counit.lTensor (ShuffleAlgebra R X) T =
        Algebra.TensorProduct.map (AlgHom.id R _)
          (Bialgebra.counitAlgHom R (ShuffleAlgebra R X)) T := by
    intro T
    induction T with
    | tmul m n => rfl
    | add T₁ T₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  rw [e, symbolGapSum, map_gapSum, gapSum_eq_tmul_one R _ b _ _
    (fun l r => by simp only [symbolI_nil, map_one])
    (fun l x g r => by simp only [Bialgebra.counitAlgHom_apply, counit_symbolI_cons L hL])
    (fun r => by simp only [List.append_nil, symbolI_nil, map_one])
    (fun x g r => by
      simp only [List.nil_append, Bialgebra.counitAlgHom_apply, counit_symbolI_cons L hL])]
  rfl

/-- **The symbol is compatible with the coproducts**, on the generators. If the letters are
linear combinations of one-letter words, then the deconcatenation coproduct of the symbol of
`𝕀(a; w; b)` is the image under `𝒮 ⊗ 𝒮` of Goncharov's coproduct of `𝕀(a; w; b)`:
`Δ (𝒮 𝕀(a; w; b)) = ∑ 𝒮 𝕀(a; U; b) ⊗ ∏ 𝒮 𝕀(gap)`, the sum being over the subwords `U` of `w`
and the product, a shuffle product, over the gaps of `U`.

The proof is an induction on the length of `w`. Both sides have the same image under the counit
of the right factor, and the same image under the splitting of the last letter of the right
factor: for the left side this is the coassociativity of deconcatenation together with
Goncharov's recursion and the induction hypothesis, and for the right side it is
`lTensor_splitLast_symbolGapSum`. -/
theorem comul_symbolI (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (a : S) (w : List S) :
    comul (R := R) (symbolI R L a w b) =
      gapSum R (fun l g r => symbolI R L l g r) b (fun U => symbolI R L a U b)
        (fun g r => symbolI R L a g r) w := by
  suffices H : ∀ n (w : List S), w.length = n →
      comul (R := R) (symbolI R L a w b) = symbolGapSum L b (fun U => symbolI R L a U b) a [] w
    from H _ w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    refine eq_of_lTensor_splitLast ?_ ?_
    · rw [Coalgebra.lTensor_counit_comul, lTensor_counit_symbolGapSum L b hL]
    · rw [lTensor_splitLast_comul, splitLast_symbolI L hL, lTensor_splitLast_symbolGapSum L b hL,
        diffSum_nil, zero_add, List.getLastD_nil]
      refine (map_diffSum L (TensorProduct.mk R _ _) tmulAssoc
        ((TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ comul.rTensor _)
        (fun u => symbolI R L a u b) (fun u => comul (symbolI R L a u b))
        (fun _ _ _ _ => rfl) a w b).trans ?_
      exact diffSum_congr _ _ _ _ _ _ _ fun u hu => ih u.length (by omega) u rfl

end Symbol

section Coproduct

variable {R : Type*} [CommRing R] {S : Type*} {X : Type*} (L : S → S → ShuffleAlgebra R X)

/-- **The symbol is compatible with the coproducts.** If the letters are linear combinations of
one-letter words, then `(𝒮 ⊗ 𝒮) ∘ Δ = Δ ∘ 𝒮`, where on the left `Δ` is Goncharov's coproduct
on formal iterated integrals and on the right `Δ` is the deconcatenation coproduct of the shuffle
algebra. In other words the symbol is a homomorphism of bialgebras. -/
theorem map_symbol_comp_comulAlgHom
    (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c])) :
    (Algebra.TensorProduct.map (symbol R L) (symbol R L)).comp (comulAlgHom R S) =
      (Bialgebra.comulAlgHom R (ShuffleAlgebra R X)).comp (symbol R L) := by
  refine algHom_ext_I fun a x w b => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_I, map_gapSum, symbol_I,
    Bialgebra.comulAlgHom_apply, comul_symbolI L b hL]
  simp only [symbol_I]

/-- The compatibility of the symbol with the coproducts, on an arbitrary element `q` of the
algebra of formal iterated integrals. -/
theorem comul_symbol (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (q : IteratedIntegral R S) :
    comul (R := R) (symbol R L q) =
      Algebra.TensorProduct.map (symbol R L) (symbol R L) (comulAlgHom R S q) :=
  (DFunLike.congr_fun (map_symbol_comp_comulAlgHom L hL) q).symm

/-- The symbol is compatible with the counits: the counit of the symbol of `q` is the counit of
`q`, if the letters are linear combinations of one-letter words. -/
theorem counit_symbol (hL : ∀ x y, L x y ∈ Submodule.span R (Set.range fun c : X => of R [c]))
    (q : IteratedIntegral R S) :
    counit (R := R) (symbol R L q) = counitAlgHom R S q := by
  have : (Bialgebra.counitAlgHom R (ShuffleAlgebra R X)).comp (symbol R L) = counitAlgHom R S :=
    algHom_ext_I fun a x w b => by
      rw [AlgHom.comp_apply, symbol_I, Bialgebra.counitAlgHom_apply, counit_symbolI_cons L hL,
        counitAlgHom_I_cons]
  exact DFunLike.congr_fun this q

end Coproduct

end IteratedIntegral

end MotivicCoaction
