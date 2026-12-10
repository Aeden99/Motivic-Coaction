/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Shuffle.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Abel

/-!
# The shuffle algebra on words

Let `R` be a commutative ring and `X` a type of letters. The shuffle algebra
`ShuffleAlgebra R X` is the free `R`-module on the words in `X`, with the *shuffle product*: the
product of two words `u` and `v` is the sum of all words obtained by interleaving `u` and `v`
while keeping the order of the letters of `u` and of `v`. On words it is determined by

`∅ ⧢ w = w ⧢ ∅ = w`,   `(a u) ⧢ (b v) = a (u ⧢ b v) + b (a u ⧢ v)`.

This product is commutative and associative with unit the empty word. Iterated integrals multiply
by this rule, which is why the shuffle algebra is the ring of functions on the de Rham fundamental
group of the projective line minus a finite set of points.

The commutative semiring and the algebra structure are defined for a commutative semiring `R` of
coefficients, and the commutative ring structure for a commutative ring `R`.

## Main definitions

* `MotivicCoaction.ShuffleAlgebra.shuffle R u v`: the shuffle of two words.
* `MotivicCoaction.ShuffleAlgebra.instCommSemiring`, `MotivicCoaction.ShuffleAlgebra.instCommRing`,
  `MotivicCoaction.ShuffleAlgebra.instAlgebra`: the commutative algebra structure.

## Main statements

* `MotivicCoaction.ShuffleAlgebra.of_mul_of`: the product of two basis vectors is the shuffle of
  the two words.
* `MotivicCoaction.ShuffleAlgebra.cons_mul_cons`: the recursion
  `a p * b q = a (p * b q) + b (a p * q)` for arbitrary elements `p` and `q`.
* `MotivicCoaction.ShuffleAlgebra.shuffle_comm`: the shuffle of words is commutative.
* `MotivicCoaction.ShuffleAlgebra.of_singleton_pow`: the `n`-th shuffle power of a letter `x` is
  `n !` times the word `x ⋯ x` of length `n`.
-/

@[expose] public section

namespace MotivicCoaction

namespace ShuffleAlgebra

section Semiring

variable {R : Type*} [CommSemiring R] {X : Type*}

variable (R) in
/-- The shuffle of two words: the sum of all words obtained by interleaving `u` and `v` while
keeping the order of the letters of `u` and of `v`. It is defined by recursion on both words,
according to the first letter of the result. -/
noncomputable def shuffle : List X → List X → ShuffleAlgebra R X
  | [], v => of R v
  | a :: u, [] => of R (a :: u)
  | a :: u, b :: v => cons a (shuffle u (b :: v)) + cons b (shuffle (a :: u) v)
termination_by u v => u.length + v.length

@[simp]
theorem shuffle_nil_left (v : List X) : shuffle R [] v = of R v := by
  rw [shuffle]

@[simp]
theorem shuffle_nil_right (u : List X) : shuffle R u [] = of R u := by
  cases u <;> rw [shuffle]

theorem shuffle_cons_cons (a b : X) (u v : List X) :
    shuffle R (a :: u) (b :: v) =
      cons a (shuffle R u (b :: v)) + cons b (shuffle R (a :: u) v) := by
  rw [shuffle]

/-- The shuffle of two words does not depend on their order. -/
theorem shuffle_comm (u v : List X) : shuffle R u v = shuffle R v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv => rw [shuffle_cons_cons, shuffle_cons_cons, ihu, ihv, add_comm]

/-- The shuffle product as a bilinear map. It sends two words to their shuffle. -/
noncomputable def mulBilin :
    ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X →ₗ[R] ShuffleAlgebra R X :=
  lift fun u => lift fun v => shuffle R u v

/-- The shuffle product is bilinear. Associativity, commutativity and the unit are part of
`MotivicCoaction.ShuffleAlgebra.instCommSemiring`. -/
noncomputable instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (ShuffleAlgebra R X) where
  mul p q := mulBilin p q
  left_distrib p q r := map_add (mulBilin p) q r
  right_distrib p q r := LinearMap.map_add₂ mulBilin p q r
  zero_mul p := LinearMap.map_zero₂ mulBilin p
  mul_zero p := map_zero (mulBilin p)

theorem mul_def (p q : ShuffleAlgebra R X) : p * q = mulBilin p q := rfl

/-- The product of two basis vectors is the shuffle of the two words. -/
theorem of_mul_of (u v : List X) : of R u * of R v = shuffle R u v := by
  rw [mul_def, mulBilin, lift_of, lift_of]

/-- Scalars can be moved out of the left factor of a shuffle product. -/
instance instIsScalarTower : IsScalarTower R (ShuffleAlgebra R X) (ShuffleAlgebra R X) where
  smul_assoc r p q := by
    rw [smul_eq_mul, smul_eq_mul, mul_def, mul_def, map_smul, LinearMap.smul_apply]

/-- Scalars can be moved out of the right factor of a shuffle product. -/
instance instSMulCommClass : SMulCommClass R (ShuffleAlgebra R X) (ShuffleAlgebra R X) where
  smul_comm r p q := by
    rw [smul_eq_mul, smul_eq_mul, mul_def, mul_def, map_smul]

/-- The recursion that defines the shuffle product, for arbitrary elements `p` and `q` in place
of words: `a p * b q = a (p * b q) + b (a p * q)`. Most properties of the shuffle product are
proved by induction from this identity. -/
theorem cons_mul_cons (a b : X) (p q : ShuffleAlgebra R X) :
    cons a p * cons b q = cons a (p * cons b q) + cons b (cons a p * q) := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v => simp only [cons_of, of_mul_of, shuffle_cons_cons]
    | add q₁ q₂ h₁ h₂ =>
      simp only [map_add, mul_add, h₁, h₂]
      abel
    | smul r q h => simp only [map_smul, mul_smul_comm, h, smul_add]
  | add p₁ p₂ h₁ h₂ =>
    simp only [map_add, add_mul, h₁, h₂]
    abel
  | smul r p h => simp only [map_smul, smul_mul_assoc, h, smul_add]

protected theorem mul_comm (p q : ShuffleAlgebra R X) : p * q = q * p := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v => rw [of_mul_of, of_mul_of, shuffle_comm]
    | add q₁ q₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | smul r q h => rw [mul_smul_comm, smul_mul_assoc, h]
  | add p₁ p₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | smul r p h => rw [smul_mul_assoc, mul_smul_comm, h]

theorem of_nil_mul (p : ShuffleAlgebra R X) : of R [] * p = p := by
  induction p using induction_on with
  | of v => rw [of_mul_of, shuffle_nil_left]
  | add p q hp hq => rw [mul_add, hp, hq]
  | smul r p h => rw [mul_smul_comm, h]

theorem mul_of_nil (p : ShuffleAlgebra R X) : p * of R [] = p := by
  rw [ShuffleAlgebra.mul_comm, of_nil_mul]

/-- Associativity of the shuffle product on words, by induction on the three words. -/
theorem of_mul_of_mul_of (u v w : List X) :
    of R u * of R v * of R w = of R u * (of R v * of R w) := by
  induction u generalizing v w with
  | nil => rw [of_nil_mul, of_nil_mul]
  | cons a u ihu =>
    induction v generalizing w with
    | nil => rw [mul_of_nil, of_nil_mul]
    | cons b v ihv =>
      induction w with
      | nil => rw [mul_of_nil, mul_of_nil]
      | cons c w ihw =>
        have h₁ := ihu (b :: v) (c :: w)
        have h₂ := ihv (c :: w)
        rw [of_cons b v, of_cons c w] at h₁
        rw [of_cons a u, of_cons c w] at h₂
        rw [of_cons a u, of_cons b v] at ihw
        rw [of_cons a u, of_cons b v, of_cons c w]
        generalize of R u = x at h₁ h₂ ihw ⊢
        generalize of R v = y at h₁ h₂ ihw ⊢
        generalize of R w = z at h₁ h₂ ihw ⊢
        have e₁ : cons a x * cons b y = cons a (x * cons b y) + cons b (cons a x * y) :=
          cons_mul_cons a b x y
        have e₂ : cons b y * cons c z = cons b (y * cons c z) + cons c (cons b y * z) :=
          cons_mul_cons b c y z
        calc cons a x * cons b y * cons c z
            = cons a (x * cons b y * cons c z) + cons b (cons a x * y * cons c z) +
                cons c (cons a x * cons b y * z) := by
              rw [e₁, add_mul, add_mul, map_add, cons_mul_cons a c, cons_mul_cons b c]
              abel
          _ = cons a (x * (cons b y * cons c z)) + cons b (cons a x * (y * cons c z)) +
                cons c (cons a x * (cons b y * z)) := by rw [h₁, h₂, ihw]
          _ = cons a x * (cons b y * cons c z) := by
              rw [e₂, mul_add, mul_add, map_add, cons_mul_cons a b, cons_mul_cons a c]
              abel

protected theorem mul_assoc (p q r : ShuffleAlgebra R X) : p * q * r = p * (q * r) := by
  induction p using induction_on with
  | of u =>
    induction q using induction_on with
    | of v =>
      induction r using induction_on with
      | of w => exact of_mul_of_mul_of u v w
      | add r₁ r₂ h₁ h₂ => rw [mul_add, mul_add, mul_add, h₁, h₂]
      | smul c r h => rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, h]
    | add q₁ q₂ h₁ h₂ => rw [mul_add, add_mul, add_mul, mul_add, h₁, h₂]
    | smul c q h => rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h]
  | add p₁ p₂ h₁ h₂ => rw [add_mul, add_mul, add_mul, h₁, h₂]
  | smul c p h => rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, h]

/-- The shuffle algebra is a commutative semiring. The unit is the empty word. -/
noncomputable instance instCommSemiring : CommSemiring (ShuffleAlgebra R X) where
  one := of R []
  one_mul := of_nil_mul
  mul_one := mul_of_nil
  mul_assoc := ShuffleAlgebra.mul_assoc
  mul_comm := ShuffleAlgebra.mul_comm
  natCast n := (n : R) • of R []
  natCast_zero := by rw [Nat.cast_zero, zero_smul]
  natCast_succ n := by
    rw [Nat.cast_succ, add_smul, one_smul]
    rfl

/-- The empty word is the unit of the shuffle algebra. -/
@[simp]
theorem of_nil : of R ([] : List X) = 1 := rfl

theorem one_def : (1 : ShuffleAlgebra R X) = of R [] := rfl

theorem natCast_def (n : ℕ) : (n : ShuffleAlgebra R X) = (n : R) • (1 : ShuffleAlgebra R X) := rfl

/-- The shuffle algebra is an algebra over the ring of coefficients. -/
noncomputable instance instAlgebra : Algebra R (ShuffleAlgebra R X) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

theorem algebraMap_apply (r : R) :
    algebraMap R (ShuffleAlgebra R X) r = r • (1 : ShuffleAlgebra R X) := rfl

/-- The product of a letter with a word of the form `b v`. -/
theorem cons_one_mul_cons (a b : X) (q : ShuffleAlgebra R X) :
    cons a 1 * cons b q = cons a (cons b q) + cons b (cons a 1 * q) := by
  rw [cons_mul_cons, one_mul]

/-- The shuffle product of a letter `x` with the word `x ⋯ x` of length `n` is `n + 1` times
the word `x ⋯ x` of length `n + 1`: the new letter can be inserted in `n + 1` places. -/
theorem of_singleton_mul_of_replicate (x : X) (n : ℕ) :
    of R [x] * of R (List.replicate n x) = (n + 1) • of R (List.replicate (n + 1) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : of R [x] = cons x (1 : ShuffleAlgebra R X) := by rw [one_def, cons_of]
    have h₂ : ∀ k : ℕ, of R (List.replicate (k + 1) x) = cons x (of R (List.replicate k x)) :=
      fun k => by rw [List.replicate_succ, cons_of]
    rw [h₂ n, h₁, cons_mul_cons, one_mul, ← h₁, ih, map_nsmul, ← h₂ n, ← h₂ (n + 1)]
    exact (succ_nsmul' _ (n + 1)).symm

/-- The `n`-th shuffle power of a letter `x` is `n !` times the word `x ⋯ x` of length `n`. For
iterated integrals this is the formula `(∫ ω) ^ n = n ! ∫ ω ⋯ ω`. -/
theorem of_singleton_pow (x : X) (n : ℕ) :
    of R [x] ^ n = n.factorial • of R (List.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, mul_smul_comm, of_singleton_mul_of_replicate, smul_smul,
      Nat.factorial_succ, mul_comm]

end Semiring

section Ring

variable {R : Type*} [CommRing R] {X : Type*}

/-- Over a ring of coefficients the shuffle algebra is an additive group. -/
noncomputable instance instAddCommGroup : AddCommGroup (ShuffleAlgebra R X) :=
  toFinsuppEquiv.addCommGroup

@[simp]
theorem toFinsupp_neg (p : ShuffleAlgebra R X) : (-p).toFinsupp = -p.toFinsupp := rfl

@[simp]
theorem toFinsupp_sub (p q : ShuffleAlgebra R X) :
    (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := rfl

/-- Over a commutative ring of coefficients the shuffle algebra is a commutative ring. -/
noncomputable instance instCommRing : CommRing (ShuffleAlgebra R X) where
  intCast z := (z : R) • of R []
  intCast_ofNat n := by
    rw [Int.cast_natCast]
    rfl
  intCast_negSucc n := by
    rw [Int.cast_negSucc, neg_smul]
    rfl

end Ring

end ShuffleAlgebra

end MotivicCoaction
