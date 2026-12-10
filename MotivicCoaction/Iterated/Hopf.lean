/-
Copyright (c) 2026 Devansh Bhardwaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MotivicCoaction.Iterated.Graded
public import MotivicCoaction.Iterated.ConnectedGraded

/-!
# The Hopf algebra of formal iterated integrals

The algebra of formal iterated integrals `𝕀(a; a₁, …, aₘ; b)` with Goncharov's coproduct is a
bialgebra (`MotivicCoaction.Iterated.Coassoc`). It is graded by the length of words, its
coproduct is homogeneous, and its component of degree `0` consists of the scalars
(`MotivicCoaction.Iterated.Graded`). A connected graded bialgebra has an antipode
(`MotivicCoaction.Iterated.ConnectedGraded`), so the algebra of formal iterated integrals is a
Hopf algebra. The antipode is given by Takeuchi's formula, the geometric series in
`η ∘ ε - id` for the convolution product, and no closed formula for it is proved here.

## Main definitions

* `MotivicCoaction.IteratedIntegral.instHopfAlgebra`: the Hopf algebra structure.
-/

@[expose] public section

open Coalgebra

namespace MotivicCoaction

namespace IteratedIntegral

variable (R : Type*) [CommRing R] (S : Type*)

/-- **The algebra of formal iterated integrals with Goncharov's coproduct is a Hopf algebra**,
as a connected graded bialgebra for the grading by the length of words. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (IteratedIntegral R S) :=
  ConnectedGraded.hopfAlgebra (grading R S) (fun _ _ hx => comul_mem_tensorGrading hx)
    (grading_zero R S).le

/-- The bialgebra underlying the Hopf algebra of formal iterated integrals is the bialgebra of
`MotivicCoaction.Iterated.Coassoc`, by definition. -/
theorem hopfAlgebra_toBialgebra :
    (HopfAlgebraStruct.toBialgebra : Bialgebra R (IteratedIntegral R S)) = instBialgebra R S :=
  rfl

end IteratedIntegral

end MotivicCoaction
