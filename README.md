# Motivic Coaction

A period is a number obtained by integrating an algebraic differential form over a region described by polynomial equations and inequalities. The numbers $\log 2 = \int_1^2 dt/t$ and $2\pi i = \oint dz/z$ are periods, and so are the values of polylogarithms, the multiple zeta values and many of the Feynman integrals of particle physics. The motivic coaction breaks a period into simpler pieces while keeping track of how the pieces fit together, and over the last decade it has become a practical tool for computing and organizing Feynman integrals.

This repository is a library for the proof assistant [Lean 4](https://lean-lang.org), built on [Mathlib](https://github.com/leanprover-community/mathlib4), Lean's library of formalized mathematics. It states the algebra of the motivic coaction and proves it, with every step checked by the computer, and it works through the logarithm and the dilogarithm in full.

It does not construct motives, and it uses no algebraic geometry. What it formalizes is the part of the theory that is pure linear algebra. The section [What this is not](#what-this-is-not-and-what-is-still-missing) describes what is still missing, here and in Lean, before the word motivic is fully earned.

## Periods and the coaction

A period on its own is only a number, and a number forgets where it came from. The idea behind motivic periods, developed by Kontsevich and Zagier, by Nori, and in the form used here by Brown, is to keep the geometry together with the number. A motivic period is recorded as a triple $[X, \gamma, \omega]$, where $X$ is a space, $\gamma$ is a cycle on it to integrate over and $\omega$ is a differential form to integrate. Its value is the number $\int_\gamma \omega$. Triples obey linear relations that come from maps between spaces, such as changes of variables, and different triples can have the same value.

The coaction acts on a triple by

```math
\Delta\,[X, \gamma, \omega] = \sum_i\, [X, \gamma, e_i] \otimes [X, e_i^\vee, \omega],
```

where $(e_i)$ is a basis of the de Rham cohomology of $X$, the closed forms on $X$ up to exact forms, and $(e_i^\vee)$ is the dual basis. A physicist can read this as inserting a complete set of states between the cycle and the form, $\omega = \sum_i e_i^\vee(\omega) e_i$, except that the two halves are kept apart in a tensor product instead of being multiplied back together. The left half is again a motivic period. The right half is a de Rham period, which is built from forms alone and contains no cycle.

If $P$ is the period matrix of $X$, with rows labelled by cycles and columns by forms, the same formula says that the coaction multiplies matrices while keeping the factors apart,

```math
\Delta P^{\mathfrak m}_{jk} = \sum_i P^{\mathfrak m}_{ji} \otimes P^{\mathfrak{dr}}_{ik}.
```

Here and below the superscript $\mathfrak m$ marks a motivic period and $\mathfrak{dr}$ a de Rham period.

In physics the coaction is used through Brown's coaction principle and through the diagrammatic coaction of Abreu, Britto, Duhr and Gardi. Two rules make it useful. A discontinuity comes from carrying a cycle around a singular point, so it acts only on the left factor, and a derivative acts on forms, so it acts only on the right factor. For the logarithm and the dilogarithm the formulas used in practice are

```math
\Delta \log x = 1 \otimes \log x + \log x \otimes 1, \qquad
\Delta\,\mathrm{Li}_2(x) = 1 \otimes \mathrm{Li}_2(x) + \mathrm{Li}_1(x) \otimes \log x + \mathrm{Li}_2(x) \otimes 1,
```

with $\mathrm{Li}_1(x) = -\log(1-x)$. Both are proved in this library, in the precise form described below.

These formulas are used inside long calculations, where a sign, a convention or an unstated assumption can go wrong without anyone noticing. That is the reason for a formal proof. A proof assistant forces every assumption into the open and checks every step. Writing the theory out in Lean also separates what is elementary linear algebra from what needs the full theory of motives, and it shows what Mathlib would still need for the rest.

## What the library proves

The results are described here in words, with the main formulas. Each one is proved in full in the Lean files, and the table in [How the files are organized](#how-the-files-are-organized) says where.

### A general setting

The proofs use only linear algebra, so the library works in more generality than cohomology. A diagram is a collection of objects with arrows between them, with no rule for composing arrows, as in Nori's construction of motives. A fibre on a diagram assigns a finite free module to each object and a linear map to each arrow. The two fibres to keep in mind are Betti cohomology, whose dual is singular homology so that cycles are functionals on it, and algebraic de Rham cohomology.

For two fibres $F$ and $G$, the formal matrix coefficients are the triples $[X, \gamma, v]$ with $\gamma$ a linear functional on $F(X)$ and $v$ a vector in $G(X)$. They are linear in $\gamma$ and in $v$, and there is one relation for each arrow $f : X \to Y$,

```math
[X,\ \gamma \circ F(f),\ v] = [Y,\ \gamma,\ G(f)\,v],
```

which is the change of variables formula in abstract form. When $F$ is Betti cohomology and $G$ is de Rham cohomology the triples are formal periods, and when both are de Rham cohomology they are formal de Rham periods. In the language of category theory, the space they span is a coend.

### The coaction is well defined

The formula for the coaction uses a basis, and the triples are subject to relations. Before the formula means anything one has to check that it does not depend on the basis and that it respects every relation. Both facts follow from one lemma of linear algebra, which is the technical heart of the library. Let $f : V \to W$ be a linear map between finite free modules, $(b_i)$ a basis of $V$ and $(c_j)$ a basis of $W$. Then

```math
\sum_i f(b_i) \otimes b_i^\vee = \sum_j c_j \otimes (c_j^\vee \circ f).
```

For the proof, expand $f(b_i)$ in the basis $(c_j)$ on the left and $c_j^\vee \circ f$ in the basis $(b_i^\vee)$ on the right. Both sides become $\sum_{i,j} c_j^\vee(f(b_i)) c_j \otimes b_i^\vee$. When $f$ is the identity, the lemma says that the complete set of states $\sum_i b_i \otimes b_i^\vee$ is the same in every basis. Mathlib has this element only over a field, and lists its independence of the basis as future work, so this part of the library could be contributed to Mathlib.

The coaction is coassociative, which means that after a first split, splitting the left factor again or the right factor again gives the same result. It has a counit, which sends a de Rham period $[X, \eta, \omega]$ to the number $\eta(\omega)$. So the de Rham periods form a coalgebra, the structure dual to an algebra, in which elements are split rather than multiplied, and the motivic periods form a comodule over it, a space on which the coalgebra acts by splitting.

### Comparisons and period matrices

Integration pairs cycles with forms. In general, a comparison between two fibres is a pairing between them at every object, compatible with all the arrows. A comparison sends each triple $[X, \gamma, v]$ to the number $\langle \gamma, v \rangle$, and this period map is well defined exactly because of the compatibility. Conversely, every linear map out of the formal matrix coefficients is the period map of exactly one comparison, so the formal matrix coefficients are the most general place in which periods can live.

Comparisons can be composed, and composition multiplies period matrices. The coaction is the universal form of this multiplication. For comparisons $c$ and $d$, the period map of the composite is obtained by applying the coaction, then the period map of $c$ to the left factor and that of $d$ to the right factor, and multiplying,

```math
\mathrm{per}_{c \cdot d} = m \circ (\mathrm{per}_c \otimes \mathrm{per}_d) \circ \Delta .
```

So changing the comparison by a symmetry of the de Rham side changes all periods at once, in the way the coaction prescribes. For the logarithm this is the familiar ambiguity $\log x \mapsto \nu + \lambda \log x$ and $2\pi i \mapsto \lambda \cdot 2\pi i$ for constants $\lambda$ and $\nu$. Everything is also compatible with maps of diagrams, so an identity proved in a small diagram remains true in every larger diagram that contains it.

### The universal property

The matrix coefficients $[X, \eta, v]$ of a single fibre $G$ form a coalgebra, which coacts on every module $G(X)$ by $v \mapsto \sum_i e_i \otimes [X, e_i^\vee, v]$, and every arrow of the diagram respects this coaction. The library proves that this coalgebra is the universal one. Any coalgebra that coacts on all the modules $G(X)$ in a way that every arrow respects receives exactly one coalgebra map from it that is compatible with the two coactions. This is the algebraic core of Tannakian reconstruction, which rebuilds a symmetry group from its action on representations, and of Nori's description of his motives as comodules over a coalgebra built from a diagram. The proof uses no bases.

### Products

Cohomology has products, through the Künneth formula. When the diagram has a tensor product of objects, together with the arrows that make it associative and unital, and the fibres turn it into the tensor product of modules, formal periods can be multiplied,

```math
[X, \gamma, v] \cdot [Y, \gamma', v'] = [X \otimes Y,\ \gamma \otimes \gamma',\ v \otimes v'],
```

up to the identifications that the fibres provide. They form a ring, which is commutative when the tensor product is symmetric. The library proves that the coaction and the counit are ring homomorphisms, so the de Rham periods of a fibre form a bialgebra. The period map is a ring homomorphism whenever the period of a product is the product of the periods, which for integration is Fubini's theorem.

### Inverses and the antipode

When every object has a dual, as in the usual categories of motives, there is an antipode, the algebraic counterpart of inverting a matrix. It sends a triple to the triple at the dual object in which the functional and the vector have exchanged roles,

```math
S\,[X, \gamma, v] = [X^\vee,\ v,\ \gamma],
```

where $v$ is now read as a functional and $\gamma$ as a vector, through the identification of the modules of the dual object with the dual modules. The de Rham periods then form a Hopf algebra. Between two different fibres the antipode satisfies the identities which say that the isomorphisms from one fibre to the other form a torsor, and these identities have a consequence that is easy to state. Every comparison that respects products is invertible, and its inverse is obtained from the antipode, $\mathrm{per}_{c^{-1}} = \mathrm{per}_c \circ S$. In matrix terms, at every object the period matrix has a two-sided inverse, and the antipode computes it. This is the linear algebra behind a theorem of Deligne and Milne, that a morphism of fibre functors on a rigid tensor category is an isomorphism (Tannakian categories, Proposition 1.13). When the products are commutative, the same theorem shows without any computation that the antipode is multiplicative and that applying it twice gives the identity.

### Discontinuities and vanishing cycles

A linear operator on the Betti side, such as the monodromy obtained by carrying every cycle once around a singular point, acts on periods through the left entry of the triple, and an operator on the de Rham side acts through the right entry. Since the coaction splits a triple through its middle, the library proves

```math
\Delta \circ \mathrm{Disc} = (\mathrm{Disc} \otimes \mathrm{id}) \circ \Delta ,
```

where $\mathrm{Disc}$ comes from the variation $T - 1$ of a monodromy operator $T$. This is the rule used in physics to compute discontinuities through the coaction. The rule for derivatives has the same shape, $\Delta \circ \partial = (\mathrm{id} \otimes \partial) \circ \Delta$, but a derivative is not an operator on a single fibre. It needs a family of spaces with a connection, which is not formalized.

At a simple singularity the Picard–Lefschetz formula says that going around changes each cycle $\gamma$ by a multiple of one vanishing cycle $\delta$, the multiple being an intersection number $\iota(\gamma)$. Taking this as a hypothesis, the library proves

```math
\mathrm{Disc}\,[X, \gamma, \omega] = \iota(\gamma)\,[X, \delta, \omega],
```

so the discontinuity of every period is the intersection number times the period over the vanishing cycle, and every left factor in its coaction is a period over the vanishing cycle. This is the algebraic skeleton of the use of Picard–Lefschetz theory for Landau singularities and Cutkosky's cutting rules. Nothing here produces a vanishing cycle or computes an intersection number. Both are inputs.

### Bases that are not dual to each other

In twisted cohomology, the setting for hypergeometric functions and for Feynman integrals in dimensional regularization, one rarely has a basis together with its dual basis. One has a basis $(e_i)$ of integrands and a second family $(h_j)$ of dual integrands or of contours, and what can be computed is the intersection matrix $C_{ij} = \langle e_i, h_j \rangle$. Writing $\eta_j$ for the functional $\langle \cdot, h_j \rangle$, the library proves that whenever $C$ is invertible

```math
\Delta\,[X, \gamma, \omega] = \sum_{i,j} (C^{-1})_{ji}\,[X, \gamma, e_i] \otimes [X, \eta_j, \omega],
```

which is the form in which Abreu, Britto, Duhr, Gardi and Matthew write the coaction on hypergeometric functions. For period matrices it reads $P_{c \cdot d} = P_c C^{-1} P_d$.

### Realizations

To compute examples the library uses a concrete stand-in for motives, the Betti–de Rham realizations. A realization consists of two finite free modules, a Betti side and a de Rham side, with a pairing between them that plays the role of integration, and its period matrix is the matrix of the pairing in chosen bases. A map of realizations is a pair of linear maps that respects the pairings, and each map gives relations between formal periods. When two realizations are given by period matrices $P$ and $P'$, the maps between them are exactly the pairs of matrices $A$ and $D$ with $AP = P'D$, so subobjects and quotients given by blocks of a matrix are easy to use.

Realizations can be added and multiplied. The period matrix of a tensor product is the Kronecker product of the two period matrices, the formal periods of realizations form a commutative ring, and the coaction and the period map are ring homomorphisms. A pairing between two realizations gives quadratic relations between their formal periods, which in matrices read

```math
{}^t P\,\beta\,P' = \delta ,
```

with $\beta$ a bilinear form on the Betti sides and $\delta$ one on the de Rham sides. This is the shape of the Riemann bilinear relations and, for the intersection pairings of twisted cohomology, of the twisted period relations of Cho and Matsumoto. The pairing is an input here, and no intersection pairing is constructed.

### The logarithm

The simplest interesting period matrix is that of the logarithm,

```math
P = \begin{pmatrix} 1 & \log x \\ 0 & 2\pi i \end{pmatrix},
```

with rows labelled by a path from $1$ to $x$ and a loop around $0$, and columns by two forms, the second being $dz/z$. The library computes the four entries as actual integrals, with Mathlib's analysis, for a real number $x > 0$ with $x \neq 1$. The forms are $dz/(x-1)$ and $dz/z$, and

```math
\begin{pmatrix} \int_1^x \frac{dt}{x-1} & \int_1^x \frac{dt}{t} \\[4pt] \oint \frac{dz}{x-1} & \oint \frac{dz}{z} \end{pmatrix} = \begin{pmatrix} 1 & \log x \\ 0 & 2\pi i \end{pmatrix}.
```

From the matrix it derives the coaction on the logarithm and on the Lefschetz period $\mathbb L$, whose value is $2\pi i$,

```math
\Delta \log^{\mathfrak m} = 1 \otimes \log^{\mathfrak{dr}} + \log^{\mathfrak m} \otimes \mathbb L^{\mathfrak{dr}}, \qquad \Delta\,\mathbb L^{\mathfrak m} = \mathbb L^{\mathfrak m} \otimes \mathbb L^{\mathfrak{dr}}.
```

The formulas of the physics literature contain no $\mathbb L^{\mathfrak{dr}}$. They appear when $\mathbb L^{\mathfrak{dr}}$ is set equal to $1$, which the library does by passing to the quotient of the de Rham periods by $\mathbb L^{\mathfrak{dr}} - 1$. This is the unipotent coaction. In that form $\Delta \log = 1 \otimes \log + \log \otimes 1$, and for the powers of the logarithm

```math
\Delta \frac{\log^n}{n!} = \sum_{k=0}^{n} \frac{\log^k}{k!} \otimes \frac{\log^{n-k}}{(n-k)!}.
```

Going once around $0$ adds $2\pi i$ to the logarithm. The library proves that this discontinuity acts on the left factor, with $\mathrm{Disc}(\log^{\mathfrak m}) = \mathbb L^{\mathfrak m}$ and $\mathrm{Disc}(\mathbb L^{\mathfrak m}) = 0$, so the period of the discontinuity of the logarithm is $2\pi i$. Adding the Tate realization $\mathbb Q(1)$, whose period is $1/(2\pi i)$, makes $\mathbb L^{\mathfrak m}$ invertible among formal periods, which is how $(2\pi i)^{-1}$ enters Brown's ring of motivic periods. Nothing is inverted by hand.

### The Beta function

In rank one, the twisted period relation for the Beta function $B(a, b)$ and its dual $B(-a, -b)$ holds for formal periods, not only for numbers,

```math
B^{\mathfrak m}(a, b)\, B^{\mathfrak m}(-a, -b) = \langle \varphi, \varphi^\vee \rangle\, \langle \Gamma, \Gamma^\vee \rangle ,
```

where the right side is the intersection number of the forms times that of the cycles. The de Rham periods of the local system and of its dual are inverse to each other. The two intersection numbers are inputs, not computed.

### The dilogarithm

The dilogarithm has the period matrix

```math
P = \begin{pmatrix} 1 & \mathrm{Li}_1(x) & \mathrm{Li}_2(x) \\ 0 & 2\pi i & 2\pi i \log x \\ 0 & 0 & (2\pi i)^2 \end{pmatrix}.
```

Its top left corner is the period matrix of the logarithm of $1/(1-x)$, since $\mathrm{Li}_1(x) = \log \frac{1}{1-x}$, and its bottom right corner is that of the logarithm of $x$, multiplied by $2\pi i$. The maps that include the first and project onto the second determine every formal period in the matrix, and the coaction follows,

```math
\Delta\,\mathrm{Li}_2^{\mathfrak m} = 1 \otimes \mathrm{Li}_2^{\mathfrak{dr}} + \mathrm{Li}_1^{\mathfrak m} \otimes \log^{\mathfrak{dr}}\,\mathbb L^{\mathfrak{dr}} + \mathrm{Li}_2^{\mathfrak m} \otimes (\mathbb L^{\mathfrak{dr}})^2 .
```

With $\mathbb L^{\mathfrak{dr}}$ set to $1$ this is the physics formula $\Delta \mathrm{Li}_2 = 1 \otimes \mathrm{Li}_2 + \mathrm{Li}_1 \otimes \log + \mathrm{Li}_2 \otimes 1$. In the same form, for twice the Rogers dilogarithm, $2\mathrm{Li}_2(x) + \log x \log(1-x)$, the middle term becomes antisymmetric, $\mathrm{Li}_1 \otimes \log - \log \otimes \mathrm{Li}_1$.

The discontinuities around $x = 1$ and $x = 0$ are computed as well. Around $1$ the result is $\mathrm{Disc}_1 \mathrm{Li}_2^{\mathfrak m} = -\log^{\mathfrak m} \mathbb L^{\mathfrak m}$, whose value is $-2\pi i \log x$, and around $0$ the dilogarithm has no discontinuity. The two operations do not commute, since $\mathrm{Disc}_0 \mathrm{Disc}_1 \mathrm{Li}_2^{\mathfrak m} = -(\mathbb L^{\mathfrak m})^2$ while $\mathrm{Disc}_1 \mathrm{Disc}_0 \mathrm{Li}_2^{\mathfrak m} = 0$.

The entries of this matrix are parameters standing for the functions, because Mathlib has no dilogarithm. The monodromy matrices, here and for the logarithm, are given rather than derived from analytic continuation.

### Single-valued periods

The logarithm changes when $x$ goes around $0$, but $\log|x|^2$ does not. Brown's single-valued period map turns de Rham periods into single-valued functions in this way. The library constructs it for realizations whose period matrix is invertible, as

```math
P^{\mathrm{sv}} = \sigma(P)^{-1}\, P ,
```

with $\sigma$ a ring endomorphism of the coefficients such as complex conjugation. It proves that the map respects products, and it proves Brown's formula, which writes the map through the coaction and the antipode,

```math
\mathrm{sv} = m \circ \big( (\sigma \circ \mathrm{per} \circ S) \otimes \mathrm{per} \big) \circ \Delta .
```

For the logarithm, over the complex numbers and with Mathlib's complex logarithm,

```math
\mathrm{sv}(\log^{\mathfrak{dr}}) = \log |x|^2, \qquad \mathrm{sv}(\mathbb L^{\mathfrak{dr}}) = -1 .
```

For the dilogarithm, with $\mathrm{Li}_2(z)$ kept as a parameter, the imaginary part of the single-valued period is twice the Bloch–Wigner function $D(z) = \operatorname{Im} \mathrm{Li}_2(z) + \arg(1-z) \log|z|$. For these realizations the de Rham periods form a commutative Hopf algebra, the coordinate ring of an affine group scheme, which is the formal counterpart of the motivic Galois group.

### Weights

For mixed Tate motives the de Rham side is graded by weight. The library shows that the grading passes to de Rham periods, which then form a graded commutative bialgebra, with weights adding under products and the coaction respecting weight. In the logarithm example $\log^{\mathfrak{dr}}$ has weight $2$, so its $n$-th power has weight $2n$. Weights need not be bounded below, so this grading alone does not make the de Rham periods connected.

### Words, iterated integrals and the symbol

Polylogarithms are iterated integrals, and iterated integrals multiply by the shuffle product of words. The library builds the shuffle Hopf algebra, which Mathlib does not have. Its elements are combinations of words in an alphabet. Words are multiplied by shuffling them together and split by cutting them into a beginning and an end, and the antipode sends a word of length $n$ to $(-1)^n$ times the reversed word. With one letter for $dz/z$ and one for $dz/(1-z)$, the words of $\log^k / k!$ and of $\mathrm{Li}_n$ have the coproduct

```math
\Delta\,\mathrm{Li}_{n+1} = 1 \otimes \mathrm{Li}_{n+1} + \sum_{k=0}^{n} \mathrm{Li}_{n+1-k} \otimes \frac{\log^k}{k!},
```

which is the coaction on classical polylogarithms used in physics.

For multiple polylogarithms the library formalizes Goncharov's iterated integrals $I(a_0; a_1, \dots, a_n; a_{n+1})$, which stand for the iterated integral from $a_0$ to $a_{n+1}$ of the forms $dt/(t - a_i)$. Goncharov's coproduct is a sum over the ways of keeping a subsequence of the points,

```math
\Delta\, I(a_0; a_1, \dots, a_n; a_{n+1}) = \sum_{0 = i_0 < i_1 < \dots < i_k < i_{k+1} = n+1} I(a_0; a_{i_1}, \dots, a_{i_k}; a_{n+1}) \otimes \prod_{p=0}^{k} I(a_{i_p}; a_{i_p + 1}, \dots, a_{i_{p+1} - 1}; a_{i_{p+1}}) .
```

The library proves that this coproduct is coassociative and that the algebra of these integrals is a connected graded Hopf algebra. On the way it proves a general theorem of Takeuchi, that a connected graded bialgebra always has an antipode, given by a geometric series.

The symbol is defined by Goncharov's recursion, which is the differential equation satisfied by iterated integrals. The library proves that the symbol turns products into shuffles and, provided each letter is a combination of one-letter words (as it is for logarithms), turns Goncharov's coproduct into the cutting of words. It also computes the symbol of the classical polylogarithm,

```math
\mathcal S\big(\mathrm{Li}_n(z)\big) = -(1-z) \otimes z \otimes \dots \otimes z ,
```

with $n - 1$ factors $z$. These words and integrals are formal. Nothing yet connects them to the matrix coefficients above or to actual functions.

## How much is checked

Every result above is proved in full, and Lean has checked each step. No proof is left unfinished (Lean's placeholder for a missing proof, `sorry`, does not occur anywhere), the build produces no warnings, the linter passes, and the only axioms used are the three standard ones of Lean's logic, namely propositional extensionality, the axiom of choice and the soundness of quotients. The library has 66 files and about 19,800 lines of Lean, with about 2,200 theorems and 700 definitions. GitHub builds it again automatically after every change.

## What this is not, and what is still missing

No motives are constructed here, and no algebraic geometry is used. The objects called motivic periods above are formal periods of realizations. They satisfy every relation that comes from a map of realizations, but nothing guarantees that they satisfy only the relations that hold for motives, so no statement of the form "this period is nonzero" or "these periods are independent" can be proved yet. In most examples the periods are parameters rather than actual functions. The logarithm's period matrix is the exception, since it is computed from real integrals, and even there the path, the loop and the two forms are not shown to be bases of homology and cohomology, because those groups do not yet exist in Mathlib in the form needed.

Within this repository, several things would come next. The de Rham periods form a Hopf algebra, but the group scheme it represents, its action on the fibres and the torsor of isomorphisms between the Betti and de Rham fibres are not formulated as such, since Mathlib has no convenient affine group schemes yet. A realization here uses one ring of coefficients for both sides, while twisted cohomology needs a Betti side over $\mathbb Q(e^{2\pi i s})$ and a de Rham side over $\mathbb Q(s)$, as in the work of Brown and Dupont, and matrix coefficients between fibres over different rings are not set up. Realizations carry no filtrations. Brown's category of realizations has a weight filtration on both sides, a Hodge filtration on the de Rham side and a real Frobenius, and without them the category has too many maps. A worked hypergeometric example of rank two, with an explicit intersection matrix, is missing. Finally, the shuffle algebra and Goncharov's iterated integrals are connected to each other by the symbol but not to matrix coefficients. Connecting them would need the shuffle and path composition relations, regularization at tangential base points, the motivic fundamental groupoid, and the identification of letters with actual logarithms.

In Lean and Mathlib the gaps are the following, ordered from near to far. The list was checked against the Mathlib source at the pinned version.

1. Mathlib has coalgebras, bialgebras and Hopf algebras, but no comodules, so no category of comodules and no comodule algebras.
2. The element $\sum_i b_i \otimes b_i^\vee$ exists in Mathlib only over fields. The version here covers finite free modules over a commutative ring, and finitely generated projective modules would be the natural generality.
3. Mathlib has coends, rigid monoidal categories, affine group schemes and Tannaka duality for finite groups. It does not have the Hopf algebra of a fibre functor, the equivalence between a neutral Tannakian category and the comodules over it, the torsor of isomorphisms between two fibre functors, or Nori's diagram category.
4. Pure and mixed Hodge structures, the Tate structures, and the theorem that mixed Hodge structures form an abelian category are absent.
5. Algebraic de Rham cohomology is absent. Mathlib has Kähler differentials, but not the de Rham complex of a scheme, hypercohomology or the relative cohomology of a pair.
6. Singular homology exists. Relative cohomology of pairs, its long exact sequences and finiteness for complex algebraic varieties do not.
7. Differential forms exist on normed spaces, but integration of forms over chains, Stokes' theorem in that generality, analytification and Grothendieck's comparison theorem are absent. This is the step that would turn a realization given by a matrix into a theorem about a variety.
8. There is no category of motives of any kind, and there are no mixed Tate motives over a number field or over $\mathbb Z$.
9. Polylogarithms, multiple zeta values and Chen's iterated integrals are absent, so the functions whose coaction one wants cannot yet be named. The shuffle algebra is absent from Mathlib as well, and the one here could be contributed.

A realistic route to a first theorem about actual motivic periods goes through items 1 to 3, and then through Nori's construction for a small diagram in which items 5 to 7 can be done by hand. The punctured line with the two points $1$ and $x$ marked is a good candidate, since its cohomology is explicit and the only analysis needed is the logarithm and one residue.

## Conventions

The de Rham factor of the coaction is on the right, $\Delta : \mathcal P^{\mathfrak m} \to \mathcal P^{\mathfrak m} \otimes \mathcal P^{\mathfrak{dr}}$, as in Brown's notes on motivic periods. Panzer and Schnetz put it on the left, and exchanging the two factors passes from one convention to the other. In a triple the Betti entry comes first. The Betti side of a realization is cohomology, so cycles are functionals on it, and maps of realizations go in the same direction on both sides.

The coaction proved here keeps the de Rham Lefschetz period, as in $\Delta \log^{\mathfrak m} = 1 \otimes \log^{\mathfrak{dr}} + \log^{\mathfrak m} \otimes \mathbb L^{\mathfrak{dr}}$. The formulas usual in physics are its image when $\mathbb L^{\mathfrak{dr}}$ is set to $1$, which amounts to working modulo $i\pi$ in the right factor.

## Building and using the library

Install Lean with [elan](https://github.com/leanprover/elan), then run

```
git clone https://github.com/Aeden99/Motivic-Coaction.git
cd Motivic-Coaction
lake exe cache get
lake build
```

The third command downloads a compiled copy of Mathlib, which saves hours of compiling. The versions are pinned to Lean and Mathlib v4.36.0.

To use the library in another Lean project on the same Lean version, add this to that project's `lakefile.toml`,

```
[[require]]
name = "MotivicCoaction"
git = "https://github.com/Aeden99/Motivic-Coaction"
rev = "main"
```

and write `import MotivicCoaction` at the top of a file. To check a single file, run for example `lake build MotivicCoaction.MatrixCoeff` rather than calling `lean` on the file directly, because the project's options are needed. [DEVELOPING.md](DEVELOPING.md) has notes for anyone extending the library.

## How the files are organized

All files are in the folder `MotivicCoaction`, and each begins with a description of what it contains.

| Folder | Contents |
| --- | --- |
| top level | Formal matrix coefficients and the coaction, the counit and comodules, comparisons and period maps, maps of diagrams, operators on fibres and the Picard–Lefschetz case, bases that are not dual |
| `Universal` | The universal coaction and its universal property |
| `Tensor` | Products, duals, the antipode and the invertibility of comparisons |
| `Realization` | Betti–de Rham realizations, realizations from matrices, tensor products, direct sums and pairings |
| `Perfect` | Realizations with an invertible period matrix, the Hopf algebra of de Rham periods, single-valued periods |
| `Graded` | The weight grading |
| `Shuffle` | The shuffle Hopf algebra and the free algebra |
| `Iterated` | Goncharov's iterated integrals and coproduct, connected graded Hopf algebras, the symbol |
| `Examples` | The logarithm with its integrals, powers and monodromy, the Tate twist, the Beta function relation, the dilogarithm with its monodromy and single-valued version, the words of polylogarithms |

## References

* F. Brown, *Notes on motivic periods*, Commun. Number Theory Phys. 11 (2017), 557–655, [arXiv:1512.06410](https://arxiv.org/abs/1512.06410).
* F. Brown, *Feynman amplitudes, coaction principle, and cosmic Galois group*, Commun. Number Theory Phys. 11 (2017), [arXiv:1512.06409](https://arxiv.org/abs/1512.06409).
* F. Brown and C. Dupont, *Single-valued integration and double copy*, J. Reine Angew. Math. 775 (2021), 145–196, [arXiv:1810.07682](https://arxiv.org/abs/1810.07682).
* F. Brown and C. Dupont, *Lauricella hypergeometric functions, unipotent fundamental groups of the punctured Riemann sphere, and their motivic coactions*, Nagoya Math. J. (2022), [arXiv:1907.06603](https://arxiv.org/abs/1907.06603).
* E. Panzer and O. Schnetz, *The Galois coaction on* $\phi^4$ *periods*, Commun. Number Theory Phys. 11 (2017), 657–705, [arXiv:1603.04289](https://arxiv.org/abs/1603.04289).
* S. Abreu, R. Britto, C. Duhr and E. Gardi, *Diagrammatic Hopf algebra of cut Feynman integrals: the one-loop case*, J. High Energy Phys. 12 (2017) 090, [arXiv:1704.07931](https://arxiv.org/abs/1704.07931).
* S. Abreu, R. Britto, C. Duhr, E. Gardi and J. Matthew, *From positive geometries to a coaction on hypergeometric functions*, J. High Energy Phys. 02 (2020) 122, [arXiv:1910.08358](https://arxiv.org/abs/1910.08358).
* A. B. Goncharov, *Galois symmetries of fundamental groupoids and noncommutative geometry*, Duke Math. J. 128 (2005), 209–284, [arXiv:math/0208144](https://arxiv.org/abs/math/0208144).
* A. Huber and S. Müller-Stach, *On the relation between Nori motives and Kontsevich periods*, [arXiv:1105.0865](https://arxiv.org/abs/1105.0865).
* A. Huber and S. Müller-Stach, *Periods and Nori motives*, Springer, 2017.
* P. Deligne and J. S. Milne, *Tannakian categories*, in Hodge cycles, motives, and Shimura varieties, Lecture Notes in Mathematics 900, Springer, 1982.
* K. Cho and K. Matsumoto, *Intersection theory for twisted cohomologies and twisted Riemann's period relations I*, Nagoya Math. J. 139 (1995), 67–86.
* C. Reutenauer, *Free Lie algebras*, Oxford University Press, 1993 (shuffle algebras).
* M. Takeuchi, *Free Hopf algebras generated by coalgebras*, J. Math. Soc. Japan 23 (1971), 561–582 (the antipode as a geometric series).

## License

Apache 2.0. See the [LICENSE](LICENSE) file.
