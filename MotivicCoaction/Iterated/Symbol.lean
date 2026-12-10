/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.Basic
public import MotivicCoaction.Shuffle.Basic

/-!
# The symbol of formal iterated integrals

The *symbol* of an iterated integral of logarithmic forms is an element of the tensor algebra of
its letters, the letters being the arguments of the forms `d log (x - y)`. Symbols multiply by
the shuffle product, so in this library they live in the shuffle algebra `ShuffleAlgebra R X`
of an alphabet `X`. This is the notion of symbol of the physics literature and of Goncharov. It
has nothing to do with the generators `[X, γ, v]` of matrix coefficients, which this library
never calls symbols. A word is read with the innermost integration first, so its last letter is
the outermost differential: the symbol of `Li₃ z` is `-(1 - z) ⊗ z ⊗ z`, and
`d Li₃ z = Li₂ z d log z`. This is the convention of `Examples/Polylog.lean`.

## Letters

Fix a type `S` of points and a *letter map* `L : S → S → ShuffleAlgebra R X`. The element
`L x y` stands for the letter `[x - y]` of the form `d log (x - y)`; typically it is a one-letter
word `of R [ℓ x y]`. Nothing is assumed about `L`: the letters are formal, and this file knows
neither that `x - y` is a number nor that the letter of a product is the sum of the letters of the
factors. Regularization and the dropping of constant letters are encoded by hypotheses on `L`
where they are needed, for example `L x x = 0` (the regularized letter of `x - x = 0`) and
`L 1 0 = L 0 1 = 0` (the constants `1 - 0` and `0 - 1`, whose letters vanish modulo torsion).

## Goncharov's recursion

The symbol `𝒮` of the formal iterated integral `𝕀(a₀; a₁, …, aₙ; aₙ₊₁)` is defined by

`𝒮 𝕀(a₀; ; a₁) = 1`,
`𝒮 𝕀(a₀; a₁, …, aₙ; aₙ₊₁) = ∑ᵢ 𝒮 𝕀(a₀; a₁, …, âᵢ, …, aₙ; aₙ₊₁) · (L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ)`,

where `·` is concatenation of words (`ShuffleAlgebra.concat`), with the element of degree one on
the right. This is the symbol of the differential equation of iterated integrals,
`d 𝕀(a₀; a₁, …, aₙ; aₙ₊₁) = ∑ᵢ 𝕀(a₀; …, âᵢ, …; aₙ₊₁) d log ((aᵢ₊₁ - aᵢ) / (aᵢ₋₁ - aᵢ))`. The
element `L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ` is the symbol of the integral `𝕀(aᵢ₋₁; aᵢ; aᵢ₊₁)` of length one,
and the terms of the sum are the terms of Goncharov's coproduct whose right factor has length one;
the compatibility of the symbol with the coproducts is `Iterated/SymbolCoproduct.lean`.

The sum over `i` is `IteratedIntegral.diffSum`, a recursion along the word whose closed form is
`IteratedIntegral.diffSum_eq_sum`. The recursion for the symbol terminates because the words get
shorter; in Lean it is a recursion on a bound for the length (`IteratedIntegral.symbolAux`), and
the recursion itself is the theorem `IteratedIntegral.symbolI_cons`, with closed form
`IteratedIntegral.symbolI_eq_sum`. The symbol extends to a homomorphism of algebras
`IteratedIntegral.symbol R L` from the polynomial algebra `IteratedIntegral R S` of formal iterated
integrals to the shuffle algebra: the symbol of a product is the shuffle product of the symbols.

## Small cases and the polylogarithms

* `𝒮 𝕀(a; x; b) = L b x - L a x`, the letter of `𝕀(a; x; b) = log ((b - x) / (a - x))`.
* `𝒮 𝕀(a; x, y; b) = (L b y - L a y) · (L y x - L a x) + (L b x - L a x) · (L b y - L x y)`.
* With `L p₀ p₀ = 0`, `𝒮 𝕀(p₀; p₀; z) = L z p₀`: the logarithm `log z = 𝕀(0; 0; z)` has symbol
  `z`.
* With `L p₀ p₀ = 0`, `L p₁ p₀ = 0` and `L p₀ p₁ = 0`,
  `𝒮 𝕀(p₀; p₁, p₀, …, p₀; z) = L z p₁ · L z p₀ · ⋯ · L z p₀`. In the recursion every term except
  the one removing the last letter vanishes, either because the two neighbours of the removed
  letter are equal, so that its two letters cancel, or by the hypotheses. For `p₀ = 0` and
  `p₁ = 1`, since `Liₙ z = -𝕀(0; 1, 0, …, 0; z)` with `n - 1` zeros, this gives
  `𝒮 (Liₙ z) = -(z - 1) ⊗ z ⊗ ⋯ ⊗ z`, which is `-(1 - z) ⊗ z ⊗ ⋯ ⊗ z` modulo the torsion
  letter `-1`. In the letters `a` of `dz / z` and `b` of `dz / (1 - z)` it is the word `b a ⋯ a`
  of `Examples/Polylog.lean`.

## Main definitions

* `MotivicCoaction.ShuffleAlgebra.concat`: concatenation of words, as a bilinear map.
* `MotivicCoaction.ShuffleAlgebra.concatList`: the concatenation of a list of elements.
* `MotivicCoaction.IteratedIntegral.diffSum`: the sum over the letters of a word that occurs in
  Goncharov's recursion.
* `MotivicCoaction.IteratedIntegral.symbolI R L a w b`: the symbol of `𝕀(a; w; b)`.
* `MotivicCoaction.IteratedIntegral.symbol R L`: the symbol, as a homomorphism of algebras from
  `IteratedIntegral R S` to `ShuffleAlgebra R X`.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.concat_of_of`, `MotivicCoaction.ShuffleAlgebra.concat_assoc`:
  concatenation of words, and its associativity.
* `MotivicCoaction.IteratedIntegral.symbolI_cons`,
  `MotivicCoaction.IteratedIntegral.symbolI_eq_sum`: Goncharov's recursion.
* `MotivicCoaction.IteratedIntegral.symbol_I`, `MotivicCoaction.IteratedIntegral.symbol_mul`: the
  symbol on generators and on products.
* `MotivicCoaction.IteratedIntegral.symbolI_singleton`,
  `MotivicCoaction.IteratedIntegral.symbolI_pair`: the cases of length one and two.
* `MotivicCoaction.IteratedIntegral.symbolI_log`: the symbol of the logarithm.
* `MotivicCoaction.IteratedIntegral.symbolI_polylog`,
  `MotivicCoaction.IteratedIntegral.symbol_polylog`,
  `MotivicCoaction.IteratedIntegral.symbol_neg_polylog`: the symbol of the classical
  polylogarithms.
-/

@[expose] public section

open scoped TensorProduct

namespace MotivicCoaction

namespace ShuffleAlgebra

section Concat

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- Concatenation of words, extended bilinearly to the shuffle algebra, so that
`concat (of R u) (of R v) = of R (u ++ v)`. It is a second product on the module of words. It is
not the shuffle product `*` of the shuffle algebra, and it is not commutative. -/
noncomputable def concat : ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X :=
  lift fun u => lift fun v => of R (u ++ v)

/-- The concatenation of two basis vectors is the basis vector of the concatenated word. -/
@[simp]
theorem concat_of_of (u v : List X) : concat (of R u) (of R v) = of R (u ++ v) := by
  rw [concat, lift_of, lift_of]

/-- The empty word is a left unit for concatenation. -/
@[simp]
theorem concat_one_left (p : ShuffleAlgebra R X) : concat 1 p = p := by
  induction p using induction_on with
  | of v => rw [one_def, concat_of_of, List.nil_append]
  | add p q hp hq => rw [map_add, hp, hq]
  | smul r p h => rw [map_smul, h]

/-- The empty word is a right unit for concatenation. -/
@[simp]
theorem concat_one_right (p : ShuffleAlgebra R X) : concat p 1 = p := by
  induction p using induction_on with
  | of u => rw [one_def, concat_of_of, List.append_nil]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq]
  | smul r p h => rw [map_smul, LinearMap.smul_apply, h]

/-- Concatenation is associative. -/
theorem concat_assoc (p q r : ShuffleAlgebra R X) :
    concat (concat p q) r = concat p (concat q r) := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v =>
      induction r using induction_on with
      | of w => simp only [concat_of_of, List.append_assoc]
      | add r₁ r₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | smul c r h => simp only [map_smul, h]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | smul c q h => simp only [map_smul, LinearMap.smul_apply, h]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul c p h => simp only [map_smul, LinearMap.smul_apply, h]

/-- Prepending a letter commutes with concatenation on the right. -/
theorem concat_cons (a : X) (p q : ShuffleAlgebra R X) :
    concat (cons a p) q = cons a (concat p q) := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v => simp only [cons_of, concat_of_of, List.cons_append]
    | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | smul c q h => simp only [map_smul, h]
  | add p₁ p₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | smul c p h => simp only [map_smul, LinearMap.smul_apply, h]

/-- The concatenation of a list of elements of the shuffle algebra, from left to right. The
concatenation of the empty list is the empty word `1`. -/
noncomputable def concatList : List (ShuffleAlgebra R X) → ShuffleAlgebra R X
  | [] => 1
  | p :: ps => concat p (concatList ps)

@[simp]
theorem concatList_nil : concatList ([] : List (ShuffleAlgebra R X)) = 1 := rfl

@[simp]
theorem concatList_cons (p : ShuffleAlgebra R X) (ps : List (ShuffleAlgebra R X)) :
    concatList (p :: ps) = concat p (concatList ps) := rfl

theorem concatList_singleton (p : ShuffleAlgebra R X) : concatList [p] = p := by
  rw [concatList_cons, concatList_nil, concat_one_right]

/-- The concatenation of the concatenation of two lists. -/
theorem concatList_append (ps qs : List (ShuffleAlgebra R X)) :
    concatList (ps ++ qs) = concat (concatList ps) (concatList qs) := by
  induction ps with
  | nil => rw [List.nil_append, concatList_nil, concat_one_left]
  | cons p ps ih => rw [List.cons_append, concatList_cons, concatList_cons, ih, concat_assoc]

theorem concatList_append_singleton (ps : List (ShuffleAlgebra R X)) (q : ShuffleAlgebra R X) :
    concatList (ps ++ [q]) = concat (concatList ps) q := by
  rw [concatList_append, concatList_singleton]

/-- Concatenating the one-letter words of the letters of `w` gives the word `w`. -/
theorem concatList_map_of (w : List X) : concatList (w.map fun x => of R [x]) = of R w := by
  induction w with
  | nil => rw [List.map_nil, concatList_nil, of_nil]
  | cons x w ih => rw [List.map_cons, concatList_cons, ih, concat_of_of, List.singleton_append]

end Concat

end ShuffleAlgebra

namespace IteratedIntegral

open ShuffleAlgebra

section DiffSum

variable {R : Type*} [CommRing R] {S : Type*} {X : Type*}
  {M : Type*} [AddCommMonoid M] [Module R M] {P : Type*} [AddCommMonoid P] [Module R P]

/-- The sum over the letters `aᵢ` of a word `w = [a₁, …, aₙ]` of
`β (F (w without aᵢ)) (L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ)`, where `a₀ = l` is the letter before the word
and `aₙ₊₁ = b` the letter after it. With `β` the concatenation and `F` the symbol, this is the
right-hand side of Goncharov's recursion for the symbol. It is defined by recursion on `w`: the
first letter `x` has the neighbours `l` and the first letter of the rest (or `b`), and the
other letters are handled with `x` as the new letter on the left. -/
noncomputable def diffSum (β : M →ₗ[R] ShuffleAlgebra R X →ₗ[R] P)
    (L : S → S → ShuffleAlgebra R X) : (List S → M) → S → List S → S → P
  | _, _, [], _ => 0
  | F, l, x :: w, b =>
    β (F w) (L (w.headD b) x - L l x) + diffSum β L (fun u => F (x :: u)) x w b

variable (β : M →ₗ[R] ShuffleAlgebra R X →ₗ[R] P) (L : S → S → ShuffleAlgebra R X)

@[simp]
theorem diffSum_nil (F : List S → M) (l b : S) : diffSum β L F l [] b = 0 := rfl

/-- The recursion for `diffSum`: the term of the first letter, and the terms of the other
letters, with the first letter kept in front of the shortened words. -/
theorem diffSum_cons (F : List S → M) (l x : S) (w : List S) (b : S) :
    diffSum β L F l (x :: w) b =
      β (F w) (L (w.headD b) x - L l x) + diffSum β L (fun u => F (x :: u)) x w b := rfl

theorem diffSum_singleton (F : List S → M) (l x b : S) :
    diffSum β L F l [x] b = β (F []) (L b x - L l x) := by
  rw [diffSum_cons, diffSum_nil, add_zero, List.headD_nil]

/-- The closed form of `diffSum`: the sum over the positions `i` of `w` of the term in which the
letter at position `i` is removed, its two neighbours being read off in the word `l :: w ++ [b]`
(positions are counted from `0`, so the letter itself is at position `i + 1` of that word). -/
theorem diffSum_eq_sum (F : List S → M) (l : S) (w : List S) (b : S) :
    diffSum β L F l w b = ∑ i ∈ Finset.range w.length,
      β (F (w.eraseIdx i))
        (L ((l :: w ++ [b]).getD (i + 2) b) ((l :: w ++ [b]).getD (i + 1) b) -
          L ((l :: w ++ [b]).getD i b) ((l :: w ++ [b]).getD (i + 1) b)) := by
  induction w generalizing F l with
  | nil => simp
  | cons x w ih =>
    rw [diffSum_cons, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    cases w <;> simp

/-- `diffSum` only uses the values of `F` on words that are one letter shorter than `w`. -/
theorem diffSum_congr (F G : List S → M) (l : S) (w : List S) (b : S)
    (h : ∀ u, u.length + 1 = w.length → F u = G u) :
    diffSum β L F l w b = diffSum β L G l w b := by
  induction w generalizing F G l with
  | nil => rfl
  | cons x w ih =>
    rw [diffSum_cons, diffSum_cons, h w (List.length_cons ..).symm]
    congr 1
    exact ih _ _ x fun u hu => h (x :: u) (by rw [List.length_cons, hu, List.length_cons])

end DiffSum

section Symbol

variable (R : Type*) [CommRing R] {S : Type*} {X : Type*}

/-- The auxiliary function behind `symbolI`, by recursion on a bound `n` for the length of the
word: `symbolAux R L n a w b` is the symbol of `𝕀(a; w; b)` whenever `w` has length `n`. -/
noncomputable def symbolAux (L : S → S → ShuffleAlgebra R X) :
    ℕ → S → List S → S → ShuffleAlgebra R X
  | 0, _, _, _ => 1
  | n + 1, a, w, b => diffSum concat L (fun u => symbolAux L n a u b) a w b

/-- The symbol of the formal iterated integral `𝕀(a; w; b)`, defined by Goncharov's recursion.
See the module documentation and `symbolI_cons`. -/
noncomputable def symbolI (L : S → S → ShuffleAlgebra R X) (a : S) (w : List S) (b : S) :
    ShuffleAlgebra R X :=
  symbolAux R L w.length a w b

variable {R} (L : S → S → ShuffleAlgebra R X)

/-- The symbol of the formal iterated integral of the empty word is the empty word `1`. -/
@[simp]
theorem symbolI_nil (a b : S) : symbolI R L a [] b = 1 := rfl

/-- **Goncharov's recursion** for the symbol: the symbol of `𝕀(a; w; b)` for a nonempty word `w`
is the sum over the letters `aᵢ` of `w` of the symbol of `𝕀(a; w without aᵢ; b)` concatenated
with the one-letter element `L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ`. -/
theorem symbolI_cons (a x : S) (w : List S) (b : S) :
    symbolI R L a (x :: w) b = diffSum concat L (fun u => symbolI R L a u b) a (x :: w) b := by
  rw [symbolI, List.length_cons, symbolAux]
  refine diffSum_congr concat L _ _ a (x :: w) b fun u hu => ?_
  rw [symbolI, Nat.succ_injective (hu.trans (List.length_cons ..))]

/-- **Goncharov's recursion**, in closed form: for a nonempty word `w = [a₁, …, aₙ]` and with
`a₀ = a`, `aₙ₊₁ = b`,
`𝒮 𝕀(a₀; a₁, …, aₙ; aₙ₊₁) = ∑ᵢ 𝒮 𝕀(a₀; a₁, …, âᵢ, …, aₙ; aₙ₊₁) · (L aᵢ₊₁ aᵢ - L aᵢ₋₁ aᵢ)`,
where `·` is concatenation and the neighbours of `aᵢ` are read off in `a :: w ++ [b]`. -/
theorem symbolI_eq_sum (a : S) (w : List S) (b : S) (hw : w ≠ []) :
    symbolI R L a w b = ∑ i ∈ Finset.range w.length,
      concat (symbolI R L a (w.eraseIdx i) b)
        (L ((a :: w ++ [b]).getD (i + 2) b) ((a :: w ++ [b]).getD (i + 1) b) -
          L ((a :: w ++ [b]).getD i b) ((a :: w ++ [b]).getD (i + 1) b)) := by
  obtain ⟨x, w, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [symbolI_cons, diffSum_eq_sum]

/-- The symbol of a formal iterated integral of length one:
`𝒮 𝕀(a; x; b) = L b x - L a x`, the letter of `log ((b - x) / (a - x))`. -/
theorem symbolI_singleton (a x b : S) : symbolI R L a [x] b = L b x - L a x := by
  rw [symbolI_cons, diffSum_singleton, symbolI_nil, concat_one_left]

/-- The symbol of a formal iterated integral of length two:
`𝒮 𝕀(a; x, y; b) = (L b y - L a y) · (L y x - L a x) + (L b x - L a x) · (L b y - L x y)`,
where `·` is concatenation. The first term comes from removing `x`, the second from removing
`y`. -/
theorem symbolI_pair (a x y b : S) :
    symbolI R L a [x, y] b =
      concat (L b y - L a y) (L y x - L a x) + concat (L b x - L a x) (L b y - L x y) := by
  rw [symbolI_cons, diffSum_cons, diffSum_singleton, symbolI_singleton, symbolI_singleton,
    List.headD_cons]

variable (R) in
/-- **The symbol** of formal iterated integrals: the homomorphism of algebras from
`IteratedIntegral R S` to the shuffle algebra that sends the generator `𝕀(a; w; b)` to
`symbolI R L a w b`. Since the target carries the shuffle product, the symbol of a product of
formal iterated integrals is the shuffle product of their symbols. -/
noncomputable def symbol : IteratedIntegral R S →ₐ[R] ShuffleAlgebra R X :=
  lift fun i => symbolI R L i.left (i.head :: i.tail) i.right

/-- The symbol of the formal iterated integral `𝕀(a; w; b)` is given by Goncharov's recursion,
for every word `w` (for the empty word both sides are `1`). -/
@[simp]
theorem symbol_I (a : S) (w : List S) (b : S) : symbol R L (I R a w b) = symbolI R L a w b := by
  cases w with
  | nil => rw [I_nil, map_one, symbolI_nil]
  | cons x w => exact lift_I_cons _ a x w b

/-- The symbol of a product is the shuffle product of the symbols. -/
theorem symbol_mul (p q : IteratedIntegral R S) :
    symbol R L (p * q) = symbol R L p * symbol R L q :=
  map_mul _ p q

/-- **The symbol of the logarithm.** If the letter `L p₀ p₀` is regularized to `0`, then
`𝒮 𝕀(p₀; p₀; z) = L z p₀`. With `p₀ = 0` this is the symbol `z` of `log z = 𝕀(0; 0; z)`. -/
theorem symbolI_log (p₀ z : S) (h : L p₀ p₀ = 0) : symbolI R L p₀ [p₀] z = L z p₀ := by
  rw [symbolI_singleton, h, sub_zero]

/-- The recursion on a word `p₀ ⋯ p₀` with letters `L l p₀ = 0` and `L p₀ p₀ = 0` keeps only the
term of the last letter, which is `L z p₀`. -/
theorem diffSum_replicate (p₀ z : S) (hL₀ : L p₀ p₀ = 0) (n : ℕ) :
    ∀ (F : List S → ShuffleAlgebra R X) (l : S), L l p₀ = 0 →
      diffSum concat L F l (List.replicate (n + 1) p₀) z =
        concat (F (List.replicate n p₀)) (L z p₀) := by
  induction n with
  | zero =>
    intro F l hl
    rw [List.replicate_one, diffSum_singleton, hl, sub_zero, List.replicate_zero]
  | succ n ih =>
    intro F l hl
    have e : ∀ k, List.replicate (k + 1) p₀ = p₀ :: List.replicate k p₀ := fun k => rfl
    rw [e (n + 1), diffSum_cons, ih _ p₀ hL₀, e n, List.headD_cons, hL₀, hl, sub_zero, map_zero,
      zero_add]

/-- **The symbol of the classical polylogarithms.** Let `p₀`, `p₁`, `z` be points whose letters
satisfy `L p₀ p₀ = 0`, `L p₁ p₀ = 0` and `L p₀ p₁ = 0`. Then
`𝒮 𝕀(p₀; p₁, p₀, …, p₀; z) = L z p₁ · L z p₀ · ⋯ · L z p₀` (concatenation, with `n` letters `p₀`
in the word and `n` factors `L z p₀`). For `p₀ = 0`, `p₁ = 1` this is the symbol
`(z - 1) ⊗ z ⊗ ⋯ ⊗ z` of `𝕀(0; 1, 0, …, 0; z) = -Li_{n+1} z`. The hypothesis `L p₀ p₁ = 0` is only
used at the bottom of the recursion, for `n = 0`. -/
theorem symbolI_polylog (p₀ p₁ z : S) (hL₀ : L p₀ p₀ = 0) (hL₁₀ : L p₁ p₀ = 0)
    (hL₀₁ : L p₀ p₁ = 0) (n : ℕ) :
    symbolI R L p₀ (p₁ :: List.replicate n p₀) z =
      concatList (L z p₁ :: List.replicate n (L z p₀)) := by
  induction n with
  | zero =>
    rw [List.replicate_zero, List.replicate_zero, symbolI_singleton, hL₀₁, sub_zero,
      concatList_singleton]
  | succ n ih =>
    have e : List.replicate (n + 1) p₀ = p₀ :: List.replicate n p₀ := rfl
    rw [symbolI_cons, diffSum_cons, diffSum_replicate L p₀ z hL₀ n _ p₁ hL₁₀]
    simp only [ih]
    rw [e, List.headD_cons, sub_self, map_zero, zero_add, List.replicate_succ',
      ← List.cons_append, concatList_append_singleton]

/-- **The symbol of the polylogarithm, with letters.** If the regularized letters of the
polylogarithm are one-letter words, `L z p₁ = x₁` and `L z p₀ = x₀`, then the symbol of
`𝕀(p₀; p₁, p₀, …, p₀; z)` is the word `x₁ x₀ ⋯ x₀`. -/
theorem symbol_polylog (p₀ p₁ z : S) (x₀ x₁ : X) (hL₀ : L p₀ p₀ = 0) (hL₁₀ : L p₁ p₀ = 0)
    (hL₀₁ : L p₀ p₁ = 0) (h₁ : L z p₁ = of R [x₁]) (h₀ : L z p₀ = of R [x₀]) (n : ℕ) :
    symbol R L (I R p₀ (p₁ :: List.replicate n p₀) z) = of R (x₁ :: List.replicate n x₀) := by
  rw [symbol_I, symbolI_polylog L p₀ p₁ z hL₀ hL₁₀ hL₀₁, h₁, h₀,
    ← concatList_map_of (R := R) (x₁ :: List.replicate n x₀), List.map_cons, List.map_replicate]

/-- **The symbol of `Li_{n+1}`.** Write the letters of the polylogarithm in terms of the two
forms of `Examples/Polylog.lean`, the letter `a` of `d log z = dz / z` and the letter `b` of
`dz / (1 - z)`, so that the letter of `d log (z - 1)` is `-b`. Then the symbol of
`Li_{n+1} z = -𝕀(0; 1, 0, …, 0; z)` is the word `b a ⋯ a`, which is the word
`ShuffleAlgebra.liWord R a b n` of the classical polylogarithm. -/
theorem symbol_neg_polylog (p₀ p₁ z : S) (a b : X) (hL₀ : L p₀ p₀ = 0) (hL₁₀ : L p₁ p₀ = 0)
    (hL₀₁ : L p₀ p₁ = 0) (h₁ : L z p₁ = -of R [b]) (h₀ : L z p₀ = of R [a]) (n : ℕ) :
    symbol R L (-I R p₀ (p₁ :: List.replicate n p₀) z) = of R (b :: List.replicate n a) := by
  have e : List.replicate n (of R [a]) = (List.replicate n a).map fun x => of R [x] := by
    rw [List.map_replicate]
  rw [map_neg, symbol_I, symbolI_polylog L p₀ p₁ z hL₀ hL₁₀ hL₀₁, h₁, h₀, concatList_cons,
    map_neg, LinearMap.neg_apply, neg_neg, e, concatList_map_of, concat_of_of,
    List.singleton_append]

end Symbol

end IteratedIntegral

end MotivicCoaction
