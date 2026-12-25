# On entangled quantum loops and the Cayley plane

A maximally entangled pair is in equal coherent superposition over the links of a consistently oriented loop of at least three sites, in unknown local $`SU(d)`$ reference frames with $`d\ge2`$. One link changes sign, and all copies share the frames and reversed link. We optimize over unambiguous tests on the symmetric tensor power. One copy gives zero power. Two copies give positive power exactly on the qutrit triangle and the qubit square.

On the triangle the amplitudes are the matrix triples on which the first Tits construction builds the complexified Albert algebra, as studied by Baez and Pumplün. The rays annihilated by the unique optimal test form the complex Cayley plane, the rays of rank-one elements of the complexified Albert algebra. For equally weighted links carrying special unitary matrices on either loop, every optimal two-copy test has detection probability proportional to Wilson’s plaquette term. The multiplicativity of the octonion norm selects one optimal square test, Π₁₀. A unitary carries the square’s Hilbert space onto a tangent space of the complex Cayley plane, where the triangle test gives $`4/5`$ of the detection probability of Π₁₀. At any unit maximizer, a unit vector of largest detection probability, the triangle test recovers the Albert algebra and Cartan’s isoparametric cubic. Reflecting an annihilated state in the hyperplane orthogonal to that maximizer gives detection probability at most $`16/135`$, the probability on a reversed state of the triangle. Equality selects a compact Cayley plane, a copy of the octonionic projective plane.

This Lean 4 companion follows [version 3 of Robert R. MacGregor’s *On entangled quantum loops and the Cayley plane*](https://hexagonmath.org/abs/2612.03493v3) (24 December 2026). All references to the paper in this repository use that version, unless another is named. Appendix B of the paper names commit [`81731d98337f`](https://github.com/macgregor-sudo/entangled-quantum-loops/commit/81731d98337fcb01dcb1898badad871b6e1f6fcd), which is version 1.0.1 of this package. This version, 1.0.2, has the same Lean code; its comments and prose are revised to follow version 3 of the paper.

The statement file imports only Mathlib and states the theorems without proof. The solution file proves them, using the proof library and the definitions in `Definitions.lean`. The program Comparator checks that the statement proved is the one in `Challenge.lean`, that the proof uses only the permitted axioms, and that the Lean kernel accepts it. The comparison configuration selects eighteen statements. Some combine results from several sections, and others cover part of a longer result. The coverage table lists the library declarations for each numbered statement and the related comparisons. [Statements](src/EntangledLoops/Challenge.lean) · [Solutions](src/EntangledLoops/Solution.lean) · [Definitions](src/EntangledLoops/Definitions.lean) · [Proof library](src/QuantumLoops) · [Comparison configuration](comparator.json) · [Paper coverage](docs/PAPER-COVERAGE.tsv)

| Paper location | Compared declaration | Library declaration |
|---|---|---|
| Theorem A(i) and the classification in A(ii), Theorem 3.2 and the triangle case of Proposition A.2.1 | `Challenge.EntangledLoops.classification` | [`QuantumLoops.Main.classification`](src/QuantumLoops/Main/Classification.lean#L37) |
| Proposition A.2.1 | `Challenge.EntangledLoops.threshold` | [`QuantumLoops.Main.threshold`](src/QuantumLoops/Main/Threshold.lean#L30) |
| Theorem A(ii)–(iii) and Theorems 3.1, 3.3 and 3.4(a), triangle clauses | `Challenge.EntangledLoops.triangle` | [`QuantumLoops.Main.triangle`](src/QuantumLoops/Main/Triangle.lean#L34) |
| The square cases of Theorem A(ii)–(iii) and Theorems 3.1, 3.3 and 3.4(b), the relation and its uniqueness in Theorem 4.1, and the link-coordinate probability in Proposition 4.2 | `Challenge.EntangledLoops.square` | [`QuantumLoops.Main.square`](src/QuantumLoops/Main/Square.lean#L36) |
| Compression in Theorem B(ii)–(iii), Theorem 6.4(c) and Corollary 7.4, in matrix elements | `Challenge.EntangledLoops.restriction` | [`QuantumLoops.Main.restriction`](src/QuantumLoops/Main/Restriction.lean#L32) |
| The zero orbit in Theorem B(i), (iii) and Theorem 7.6(a), the maximum orbit in Theorem 7.6(c), and the overlap bound in Theorem 8.2 | `Challenge.EntangledLoops.theorem_B_null` | [`QuantumLoops.Main.theorem_B_null`](src/QuantumLoops/Main/TheoremBNull.lean#L38) |
| The algebra and reflection in Theorems 7.8 and 8.2, using the antiunitary map τₑ and the Jordan adjugate | `Challenge.EntangledLoops.theorem_B_real` | [`QuantumLoops.Main.theorem_B_real`](src/QuantumLoops/Main/TheoremBReal.lean#L40) |
| Equal-weight counterpart of Proposition 5.2 and Theorems 5.3–5.4 | `Challenge.EntangledLoops.four_probabilities` | [`QuantumLoops.Main.four_probabilities`](src/QuantumLoops/Main/FourProbabilities.lean#L36) |
| Unitary factorization in Theorem 7.9 | `Challenge.EntangledLoops.symmetry` | [`QuantumLoops.Main.symmetry`](src/QuantumLoops/Main/Symmetry.lean#L28) |
| Proposition 3.5 | `Challenge.EntangledLoops.holonomy` | [`QuantumLoops.Main.holonomy`](src/QuantumLoops/Main/Holonomy.lean#L35) |
| Theorem 3.1, quadratic forms on loops other than the qutrit triangle and the qubit square | `Challenge.EntangledLoops.vanishing_forms` | [`QuantumLoops.Main.vanishing_forms`](src/QuantumLoops/Main/Experiments.lean#L26) |
| Remark 7.5, nonnegative excess at the two extremes | `Challenge.EntangledLoops.excess_extremes` | [`QuantumLoops.Main.excess_extremes`](src/QuantumLoops/Main/Experiments.lean#L35) |
| Fourier expansion in Theorem 7.2(a) | `Challenge.EntangledLoops.determinant_modes` | [`QuantumLoops.Main.determinant_modes`](src/QuantumLoops/Main/Experiments.lean#L42) |
| Compression in Theorem B(ii)–(iii), Theorem 6.4(c) and Corollary 7.4, with eigenspace multiplicities | `Challenge.EntangledLoops.tangent_compression` | [`QuantumLoops.Main.tangent_compression`](src/QuantumLoops/Main/Experiments.lean#L49) |
| Theorem 7.8, multiplication from the weighted probabilities | `Challenge.EntangledLoops.measured_algebra` | [`QuantumLoops.Main.measured_algebra`](src/QuantumLoops/Main/Experiments.lean#L60) |
| Proposition 8.1(i) and its preceding maximum bound | `Challenge.EntangledLoops.square_extremum` | [`QuantumLoops.Main.square_extremum`](src/QuantumLoops/Main/Experiments.lean#L85) |
| Proposition 8.1(iii), bound for the reversal of a link | `Challenge.EntangledLoops.square_reversal` | [`QuantumLoops.Main.square_reversal`](src/QuantumLoops/Main/Experiments.lean#L95) |
| Theorem 8.3 and, from Remark 8.4, the intersection of the sets of states attaining the bound | `Challenge.EntangledLoops.preparations` | [`QuantumLoops.Main.preparations`](src/QuantumLoops/Main/Experiments.lean#L105) |

## Conventions

Write H = H(m,d) for the direct sum of m copies of the complex d × d matrices, with the Frobenius inner product, conjugate-linear in its first argument. The frames Uᵢ ∈ SU(d) give the reference state with blocks UᵢUᵢ₊₁† / √(md), with indices taken cyclically; in Lean it is `refState`. A reversal of a link multiplies exactly one block by −1 and gives a reversed state. Unless otherwise specified m ≥ 3 and d ≥ 2.

A triangle is a loop with three links and a square a loop with four. Where d is not given, d = 3 for the triangle and d = 2 for the square, and these are the paper’s three qutrit blocks and four qubit blocks. The triangle test is the paper’s qutrit test.

A $`k`$-copy test is an operator $`0\le E\le 1`$ on $`\mathrm{Sym}^k H`$. In Lean this is a positive operator on $`H^{\otimes k}`$ bounded above by the orthogonal projector onto $`\mathrm{Sym}^k H`$, which extends the test by zero. On a unit input x its detection probability is ⟨x⊗ᵏ, E x⊗ᵏ⟩, where x⊗ᵏ denotes the tensor power. The same expression defines a homogeneous function on all vectors, called its detection function. The test is *unambiguous* if E annihilates the k-th tensor power of every reference state. Its power is the infimum of its detection probability over all frames and reversed links. Write p∗(m,d,k) for the supremum of these powers over all unambiguous tests. An unambiguous test is optimal when its power equals this supremum.

The space W is the subspace of Symᵏ H orthogonal to the k-th tensor powers of all reference states. The paper writes it W_k. At k = 2, a quadratic form f is represented by the unique w in Sym² H with f(x) = ⟨w,x⊗²⟩. A projector associated with a list of forms projects onto the span of their representing vectors.

## One- and two-copy classification · `classification`

One copy gives p∗(m,d,1) = 0. Two copies give positive power exactly when (m−2)(d−1) = 2, which occurs for (m,d) = (3,3) and (4,2). In these two cases the optimal power is 16/[m²d(d+2)]. In every other case each unambiguous two-copy test has detection probability zero on **every** reversed state. On a triangle with even d no number of copies gives positive power. For odd d ≥ 3 the least number is 2d/3 if 3 divides d, and d otherwise.

## The least number of copies · `threshold`

For m ≥ 2, d ≥ 1 and any integer k ≥ 0, put γ = gcd(m,d) and j = d/γ, the paper’s d₀. Then p∗(m,d,k) > 0 if and only if at least one of the following holds.

* d is odd and k ≥ d.
* γ > 1, j is odd and k ≥ (m − m/γ)j.

Equivalently, no number of copies works exactly when j is even.

## The triangle test · `triangle`

On triples of complex 3 × 3 matrices put

    q(X,Y,Z) = (adj X − YZ, adj Y − ZX, adj Z − XY)
    N(X,Y,Z) = det X + det Y + det Z − tr(XYZ).

Here adj is the classical adjugate. The three blocks of q are the product differences of the paper with the opposite sign, Ω = −q. A product difference splits the cyclic product of the blocks into two runs. It is the product of the first run, YZ for the first block of Ω, minus the adjugate of the product of the second run, here X. The 27 entries of q represent a basis of W in the 378-dimensional symmetric square. Their projector Π₂₇ is unambiguous; the paper writes it Π_Ω. It detects every reversal with probability 16/135, the optimal power. It is the only unambiguous test of this power. On every vector x its detection function is r(x) = (2/5)‖q(x)‖².

## The square tests · `square`

For four complex 2 × 2 matrices (A,B,C,D) set

    P = AB − adj(CD)                 R = BC − adj(DA)
    ρ₁ = det A − det C               ρ₂ = det B − det D
    ρ₀ = det A + det C − det B − det D.

Π₈, Π₁₀ and Π₁₁ use respectively the eight entries of P and R, those entries with ρ₁ and ρ₂, and all eleven forms. The eleven represent a basis of W. The optimal power is 1/8. Π₁₀ is unambiguous and optimal. Among unambiguous tests, optimality is equivalent to Π₈ ≤ E ≤ Π₁₁. Each operator in this interval detects every reversal with probability 1/8. The difference Π₁₁ − Π₈ has detection probability zero on every reversed state.

The identity det P − det R = ρ₁ρ₂ gives the only polynomial relation of total degree at most two among the eleven forms, up to scalar multiples. It uses precisely the ten forms for Π₁₀. The detection function of Π₁₀ is r₁₀ = (‖P‖² + ‖R‖² + |ρ₁|² + |ρ₂|²)/2.

## Tangent compression · `restriction`

Call a unit vector a *unit zero* of r if its tensor square is annihilated by Π₂₇ (`IsCoherent` in Lean). These vectors form a single orbit up to phase, as described below. Write B(a,v) = q(a+v) − q(a) − q(v) (−dΩ_a(v) in the paper). At each unit zero a there is a complex linear isometry ι from H(4,2) onto the vectors v perpendicular to a with B(a,v) = 0. This describes the 16 complex tangent directions at the ray of a. For all u,v in H(4,2),

    ⟨(ιu)⊗², Π₂₇ (ιv)⊗²⟩ = (4/5) ⟨u⊗², Π₁₀ v⊗²⟩.

The pure squares span the symmetric square, so this identity determines the compression. The operator identity and its two multiplicities are stated in `tangent_compression`. At the reference state $`p=(I,I,I)/3`$, the tangent space is the triples of traceless blocks summing to zero. Every unit zero is the image of $`p`$ under a unitary preserving $`r`$. That unitary carries the tangent space and the compression to the new ray.

## Zeros and unit maximizers · `theorem_B_null`

Write E₆ for the unitaries preserving N, 𝟏 = (I,0,0), e₀ = 𝟏/√3 and τ(X,Y,Z) = (X†,Z†,Y†). The paper writes e for e₀ and a for a general maximizer. The entries of $`q`$ are the ordered coefficients of the differential of $`N`$ in the trace pairing. The Jordan adjugate x ↦ x♯ swaps the last two blocks of $`q(x)`$. It is also called the sharp map (`sharpMap` in Lean). A unit vector x is a unit zero of r if and only if q(x) = 0, and if and only if x♯ = 0. The unit zeros are the E₆ orbit of (E₁₁,0,0) up to unit phases, where E₁₁ is the first diagonal matrix unit. Their rays form the complex Cayley plane.

On unit vectors r ≤ 2/15. Equality holds precisely on the E₆ orbit of e₀ up to phases. Every unit x has squared overlap |⟨x,c⟩|² ≥ 1/3 with some unit zero c. All these overlaps are at most 1/3 exactly when x is a maximizer.

The real Albert algebra consists of Hermitian 3 × 3 octonionic matrices with product (ab+ba)/2 and inner product tr(a∘b). The real-linear map `albertC` identifies it isometrically and multiplicatively with J = Fix(τ) and sends its identity element to 𝟏. This identification, in the coordinates of the first Tits construction, and the Fourier identification in §7 of the paper give two coordinate systems for the same algebra. The stabilizer of e₀ in E₆ acts by Jordan automorphisms, and every such automorphism extends uniquely to that stabilizer. This is the automorphism model of compact F₄. In the group generated by E₆ and phases, each element fixing the ray of e₀ is uniquely a phase times an element of E₆ fixing e₀.

## Recovering the real algebra · `theorem_B_real`

Choose any unit maximizer e, called a in the paper. Write h = √3 e, t(w) = ⟨h,w⟩ and w ⊙ z = (w ⊗ z + z ⊗ w)/2. The following pairings recover the antiunitary map τₑ and the Jordan adjugate from the test.

    ⟨τₑ w,z⟩ = t(w)t(z) − 5 ⟨h⊗², Π₂₇(w ⊙ z)⟩
    ⟨z,x♯ₑ⟩ = (5/2) ⟨z,h⟩ ⟨h⊗², Π₂₇ x⊗²⟩ − 5 ⟨h ⊙ z, Π₂₇ x⊗²⟩.

The map τₑ is an antiunitary involution fixing e and preserving r. Its real space Jₑ = Fix(τₑ) is invariant under the stabilizer of e in E₆. Polarize the square x∘ₑx = x♯ₑ + t(x)x − t(x♯ₑ)h to define the product. At e₀ these three operations are τ, the Jordan adjugate and the original Jordan product in the triple coordinates. For every e the product closes on Jₑ. A real-linear map restricts there to a bijection with the real Albert algebra preserving the product, identity element h and trace t.

The idempotents of trace one in Jₑ are precisely the unit zeros c with ⟨e,c⟩ = 1/√3, equivalently the unit zeros c fixed by τₑ with positive real overlap. The zero rays with squared overlap 1/3 exist and form one orbit of the stabilizer of e in E₆. These rays form a compact Cayley plane.

Set Fₑ(y) = √6 ⟨τₑ(y♯ₑ),y⟩. On unit vectors y in Jₑ perpendicular to e, Fₑ is real with range [−1,1]. With C = cos θ and S = sin θ,

    r(Ce + Sy) = (2/5)(C⁴/3 + S⁴/4 − (√2/3) C S³ Fₑ(y)).

On J ∩ e₀⊥ one has Fₑ₀ = 3√6 N. A real linear isometry from this space onto Jₑ ∩ e⊥ identifies the real part of Fₑ there with Cartan’s cubic in the normalization √6 times the trace of the Jordan cube.

Finally, for a unit zero c put α = ⟨e,c⟩ and s = |α|². The reflection c − 2αe along e gives r = (8/15)s(1−s). Since s ≤ 1/3 for every unit zero c, its greatest value is 16/135, attained exactly at s = 1/3.

## Four detection probabilities at equal weights · `four_probabilities`

For any vectors a,v set r₊ = r((a+v)/√2), r₋ = r((a−v)/√2), D = 2r₊ + 2r₋ − r(a) − r(v) and b = B(a,v). Then

    D = (2/5)(2 Re⟨q(a),q(v)⟩ + ‖b‖²)
    r₋ − r₊ = −(2/5) Re⟨q(a)+q(v),b⟩.

For orthogonal unit vectors a and v, D is 9/2 times the excess Δ defined under `excess_extremes` below; it is the coefficient c₂ of the paper. At a unit zero a, D = (2/5)‖b‖². For v perpendicular to a the zero space of D is the 16-dimensional complex image of an isometry ι from H(4,2). On this space r₊ = r₋ = r(v)/4 and for v = ιu both equal r₁₀(u)/5.

At a unit maximizer e and for v perpendicular to e, D = ‖v − τₑv‖²/15. Its zeros are exactly the real 26-dimensional space Jₑ ∩ e⊥. On that space Fₑ(v) = (15/√2)(r₋ − r₊). At e₀ the difference is (2√3/5)N(v) on J ∩ e₀⊥.

## Symmetries of the triangle test · `symmetry`

A complex linear unitary V preserves r on all unit vectors if and only if V is a phase times an element of compact E₆. The library also proves that the scalar symmetries in E₆ are precisely the cube roots of unity.

## Detection on arbitrary special unitary links · `holonomy`

Replace the blocks of the reference state by arbitrary special unitary links Vᵢ divided by √(md). Put 𝒲 = Re tr(V₁⋯Vₘ)/d. On the triangle Π₂₇ gives probability (4/45)(1−𝒲). On the square every optimal test, that is, every E with Π₈ ≤ E ≤ Π₁₁, gives (1/16)(1−𝒲). On every other loop with m ≥ 3, any unambiguous two-copy test annihilates the tensor square of this input. The last clause of the Lean statement allows all natural d, taking the state with special unitary links V to be zero in dimension zero.

A sign reversal on a qutrit link takes it outside $`SU(3)`$, so the special unitary formula excludes that input.

## Vanishing quadratics on the other loops · `vanishing_forms`

Let the loop have $`m\ge3`$ links and local dimension $`d\ge2`$, and exclude the qutrit triangle and the qubit square. A homogeneous quadratic form vanishes on every reference state exactly when it has the form $`\sum_\ell c_\ell\det X_\ell`$ with $`\sum_\ell c_\ell=0`$, where the coefficients all vanish when $`d\ne2`$. Thus for qubits the allowed forms are the span of differences between link determinants.

## Nonnegative excess at the two extremes · `excess_extremes`

For a unit triangle state $`a`$ and an orthogonal unit direction $`v`$, write $`R_\pm=r((a\pm\sqrt2v)/\sqrt3)`$ and define the excess by $`\Delta(a,v)=(R_++R_-)/2-(r(a)+4r(v))/9`$. This excess is nonnegative in every such direction exactly when $`r(a)=0`$ or $`r(a)=2/15`$.

## The determinant in mode coordinates · `determinant_modes`

Write $`\omega=(-1+i\sqrt3)/2`$. For each of the three cyclic Fourier modes $`M_s=\sum_j\omega^{-js}X_j/\sqrt3`$, write $`M_s=\alpha_s I/\sqrt3+U_s`$ with $`\mathrm{tr}U_s=0`$. On traceless matrices put $`\nu(U)=\mathrm{tr}(U^2)/2`$ and $`U*V=((1-\omega^2)(UV)_0+(1-\omega)(VU)_0)/\sqrt3`$, where the subscript $`0`$ denotes the traceless part. The triangle cubic is

$$
N(x)=\alpha_0\alpha_1\alpha_2-\sum_{s=0}^2\alpha_s\nu(U_s)+\mathrm{tr}\bigl(U_0(U_1*U_2)\bigr).
$$

## The full tangent compression · `tangent_compression`

At every unit zero $`a`$ of the triangle test there is a complex linear isometry from the Hilbert space of the square onto the tangent subspace $`\{v:\langle a,v\rangle=0,\ B(a,v)=0\}`$. Through this isometry on two copies, the compressed operator is $`(4/5)\Pi_{10}`$. On the 136-dimensional symmetric square its eigenvalues are $`4/5`$ of multiplicity 10 and $`0`$ of multiplicity 126.

## Multiplication from detection probabilities · `measured_algebra`

Let $`a`$ be a unit maximizer of the triangle test. The zero vector and the vectors $`v`$ perpendicular to $`a`$ whose normalization $`v/\lVert v\rVert`$ has zero excess form a 26-dimensional real subspace $`L_a`$. For unit $`v`$ in $`L_a`$ put $`F_a(v)=(135/16)(R_--R_+)`$. Then $`R_++R_-=16/135`$, $`R_\pm=(8/135)(1\mp F_a(v))`$, and $`F_a`$ ranges over $`[-1,1]`$.

Extend $`F_a`$ homogeneously as a cubic, taking its value at zero to be zero. For $`x,y\in L_a`$, their product is the unique vector in $`\mathbb R(\sqrt3 a)+L_a`$ with trace $`\mathrm{Re}\langle x,y\rangle`$ and with the real inner product against each $`z\in L_a`$ given by the symmetric trilinear form obtained from $`F_a/\sqrt6`$. This product agrees with the recovered Jordan product. Its identity element $`\sqrt3a`$ acts as the identity on the entire complex space. The real span is closed under it and admits a real-linear bijection onto the Hermitian octonionic Albert algebra preserving the product, the identity element $`\sqrt3a`$, and the trace form.

## The maximum of the square test Π₁₀ · `square_extremum`

The detection probability of $`\Pi_{10}`$ is at most $`1/8`$ on unit vectors. Equality holds precisely for the unit vectors that a unitary preserving this probability on the entire Hilbert space of the square carries to the normalized first link $`(I,0,0,0)/\sqrt2`$.

## Reversal of a link of the square · `square_reversal`

Let $`\Pi_8\le E\le\Pi_{11}`$, and let $`x`$ be a unit vector with zero detection probability under $`E`$. After changing the sign of any single block of $`x`$, the detection probability under $`E`$ equals that under $`\Pi_8`$ and is at most $`1/8`$. For the first link, the library verifies attainment on $`(M,M,\mathrm{adj}M,\mathrm{adj}M)/(2\lVert M\rVert_F)`$ for every nonzero real diagonal $`M`$. [Sharpness](src/QuantumLoops/LinkSign/Square.lean)

## Recovering the reference states · `preparations`

Let $`x=(X,Y,Z)`$ be a unit zero of the triangle test and let $`e_0=(I,0,0)/\sqrt3`$. The state $`(-X,Y,Z)`$ has detection probability at most $`16/135`$, with equality exactly when $`x`$ is a phase times a reference state $`(U,V,(UV)^\dagger)/3`$ for $`U,V\in SU(3)`$. Both this reversal and the reflection $`x-2\langle e_0,x\rangle e_0`$ attain $`16/135`$ exactly when $`x`$ is a phase times $`(I,V,V^\dagger)/3`$.

## Scope of the formalization

The Lean library proves the numbered statements in the models of Appendix B, with Remarks 7.5 and 7.7 proved in part. The `lean_declarations` column of the paper map lists the library results, and `compared_theorem` locates related statements among the eighteen comparisons. Yokota’s diagonal normal form, quoted in the paper as Theorem 7.3 (`thm:diagonal`), has a Lean proof by maximization on an orbit. For Proposition 4.2 the comparison `square` includes the probability in link coordinates. The change to octonion coordinates and the product formula have separate proofs. [Paper coverage](docs/PAPER-COVERAGE.tsv) · [The square library](src/QuantumLoops/Square/Spinors.lean)

The complex Cayley plane is modeled by rank-one rays for the cubic $`N`$. The compact Cayley plane is modeled by the idempotents of trace one in the real Albert algebra, compact $`E_6`$ by the unitaries preserving $`N`$, and Cartan’s cubic by $`\sqrt6`$ times the trace of the Jordan cube on the real traceless space. The identifications with the varieties and groups of the literature are cited in the paper.

The comparison `four_probabilities` uses equal weights. Lemma 5.1, Proposition 5.2 and Theorems 5.3–5.4 have separate library proofs for the weighted values, the excess identity and the complex and real equality spaces. At $`p=(I,I,I)/3`$, the Fourier construction identifies the three terms of the triangle and square detection formulas. Theorems 6.4 and 7.2 hold for every admissible choice of h and ψ. Here h is a traceless Hermitian matrix with ν(h) = 1, used to give Okubo’s product an identity element, and ψ is an isomorphism of the resulting algebra with the octonions. The rank-one statements use one such choice. The mode coordinates give a determinant-preserving Albert model and a graph for the zero rays in the chart normalized by $`\alpha_0=1`$. [Weighted excess](src/QuantumLoops/Excess/Weighted.lean) · [Tangent equality space](src/QuantumLoops/Excess/Zero.lean) · [Real equality space](src/QuantumLoops/Excess/Max.lean) · [The Fourier map used here](src/QuantumLoops/Waves/Identification.lean) · [Choice of h and ψ](src/QuantumLoops/Variable/Arbitrary.lean) · [Albert model](src/QuantumLoops/Variable/ExtensionTheta.lean) · [Zero chart](src/QuantumLoops/Cubic/Plane.lean)

For Remark 7.5, Lean proves the equivalence between nonnegative excess in every orthogonal unit direction and the two extreme values. The printed mode calculation for necessity uses a different witness. For Remark 7.7, Lean constructs the inverse of the real chart and differentiates the pullback of half the trace form. The first metric derivatives vanish at the origin. Lean evaluates the standard normal-coordinate expression from the second derivatives and proves agreement with the Gauss expression, both probability identities, transport and the sharp range $`[1,4]`$. The interpretation of that expression as sectional curvature uses the geometric formula cited in the paper. [Metric derivatives](src/QuantumLoops/Geometry/Metric.lean) · [Gauss expression](src/QuantumLoops/Geometry/SquareGauss.lean) · [Transport](src/QuantumLoops/Geometry/Transport.lean) · [Endpoints](src/QuantumLoops/Geometry/Endpoints.lean)

The library proves the bound for the reflection along a unit maximizer of r₁₀ and its equality family in Proposition 8.1, the determinant arc in Proposition A.1.1, and, in §A.4, the recovery of the ten forms from the zeros of the entries of P and R at which their differential is not onto. The paper gives hand derivations for the minimum of the real trace after Proposition 3.5, the antiunitary symmetry classification after Theorem 7.9 and the projector probability for the alternative orientation after Proposition A.1.1. It also makes comparisons with Bryant’s quartic and Cartan’s coordinates outside the Lean model. [Square reflection](src/QuantumLoops/SquarePhase/Transport.lean) · [Determinant arc](src/QuantumLoops/Arc/Tolerance.lean) · [Zeros where the differential is not onto](src/QuantumLoops/Intrinsic/Square.lean) · [Paper coverage](docs/PAPER-COVERAGE.tsv)

The library also contains results that the paper does not state. In a network of directed links in dimension d ≥ 2, with at most one link between any two sites, no unambiguous two-copy test detects the reversal of a link that lies on no cycle of length three or four. The qutrit four-cycle with links 0→1, 1→2, 2→3 and 0→3 has zero two-copy power. On the triangle, Π₂₇ is the only unambiguous two-copy test with detection probability at least 16/135 on every reversal of the first two links, while a projector of rank 18 is another unambiguous test and attains 16/135 on every reversal of the first link. For 0 ≤ φ < π/4 and frames in U(3) whose determinants lie within angle φ of a common phase, the largest detection probability of Π₂₇ on the unreversed states is (16/135) sin² φ and the least on the reversed states is (16/135) cos² φ. [Networks](src/QuantumLoops/Count/NetworkCentre.lean) · [Mixed four-cycle](src/QuantumLoops/Count/MixedFourCycle.lean) · [Two links](src/QuantumLoops/Triangle/TwoLinks.lean) · [Determinants near a common phase](src/QuantumLoops/Triangle/Remarks.lean)

## Sketch of proof

Frame changes and cyclic shifts preserve the span of the reference states and act transitively on the reversed states. Every optimal test lies between the projector onto the span of the tensor powers of reversed states projected to $`W`$ and the projector onto $`W`$. The central characters of the site frames constrain the possible link degrees of a form that vanishes on reference states and not on a reversed state. Determinants and complementary minors supply forms at the permitted first degrees. On two copies, the entries of the product differences span the 27 triangle directions. The eight entries of the square’s product differences and the three determinant differences ρ₀, ρ₁, ρ₂ give the eleven square directions, of which the first eight are forced by optimality. The unique quadratic relation selects ten. [Test criterion](src/QuantumLoops/Loops/Criterion.lean) · [Copy threshold](src/QuantumLoops/Main/Threshold.lean) · [Vanishing forms](src/QuantumLoops/Routes/Forms.lean) · [Square relation](src/QuantumLoops/Square/Relation.lean)

Four probabilities per orthogonal direction give the excess. At the reference state p it is $`4/45`$ times the squared distance to the complex tangent space. At the unit maximizer e₀ it is $`8/135`$ times the squared distance to the real traceless space. On the tangent space at the reference state p, the Fourier transform turns the product differences into two norms and one composition product. The explicit isometry matches these three terms to the square and gives the factor $`4/5`$. At a unit maximizer the signed difference gives a cubic whose polarization, together with the trace form, gives the Albert product. [Excess identity](src/QuantumLoops/Excess/Weighted.lean) · [Fourier calculation](src/QuantumLoops/Waves/Exact.lean) · [Multiplication](src/QuantumLoops/Maximum/Reconstruction.lean)

At a triangle zero the determinants of the three blocks agree. Reversing the first block makes the triangle cubic four times that common determinant. The arithmetic–geometric mean inequality for the squared singular values of the blocks bounds the common determinant. Diagonalizing the reversed state then bounds detection, and equality forces the original blocks to be scaled special unitary matrices. For the square, the reversal of a link preserves the determinant differences, so on a zero of an optimal test only the eight entries of the product differences contribute after the reversal. [Triangle preparations](src/QuantumLoops/Recovery/Triangle.lean) · [Square bound](src/QuantumLoops/Spin/Bound.lean) · [Square link reversal](src/QuantumLoops/LinkSign/Square.lean)

## Mathematical sources and code attribution

The qutrit representation with three matrix summands appears in [Duff and Ferrara](https://doi.org/10.1103/PhysRevD.76.124023), *E₆ and the bipartite entanglement of three qutrits*.

The term *unambiguous* follows the state discrimination work of [Ivanović](https://doi.org/10.1016/0375-9601(87)90222-2), [Dieks](https://doi.org/10.1016/0375-9601(88)90840-7), [Peres](https://doi.org/10.1016/0375-9601(88)91034-1) and [Chefles](https://arxiv.org/abs/quant-ph/9807022). For an unambiguous test, detection excludes every reference state. For equally weighted special unitary links on the qutrit triangle or the qubit square, every optimal two-copy test gives a detection probability proportional to one minus the normalized real trace of the ordered holonomy, the [Wilson plaquette term](https://doi.org/10.1103/PhysRevD.10.2445).

For any property of pure states, [Lovitz and Lowe](https://arxiv.org/abs/2410.21417v2), Lemma 2.1 and its proof, describe the acceptance effects of tests that always accept states with the property. With the reference rays as the property, the complementary outcome on the symmetric power gives part (a) of Lemma 2.4 of the paper. For a complex homogeneous algebraic cone of three-qubit states, [Wu, Tao, Mo, Ma, Wu and Fei](https://arxiv.org/abs/2611.08233v2), §III.A, Theorem 1, describe the detection projector by the forms of degree k vanishing on the cone.

On the respective symmetric squares, Π₂₇ and Π₁₀ project onto the orthogonal complements of the Cartan squares, as in [Lichtenstein](https://doi.org/10.1090/S0002-9939-1982-0643758-8) and [Oszmaniec and Kuś](https://doi.org/10.1088/1751-8113/45/24/244034), §§3 and 5, equations (5) and (15). Under the identification with one parity of five fermionic modes, Π₁₀ is the rejection projector for a two-copy Gaussianity test on the symmetric square. This interpretation is background to the loop problem. See [de Melo, Ćwikliński and Terhal](https://doi.org/10.1088/1367-2630/15/1/013015), Lemma 2, Corollary 1 and Appendix A, Lemma 4, based on [Bravyi](https://arxiv.org/abs/quant-ph/0404180), §V, Theorem 1. [Briët, Castro-Silva, Walter and Witteveen](https://arxiv.org/abs/2610.06794v2), §5.1, Lemma 5.1, treat optimality for Gaussianity testing with perfect completeness. The square theorem optimizes detection of the reversal of a link.

The pure-spinor relation appears in [Movshev](https://arxiv.org/abs/1110.5868v2), equation (28) and the proof of Proposition 11. For the ten forms on the tangent space of the complex Cayley plane see [Landsberg and Manivel](https://doi.org/10.1007/s000140300003), §3.3, Proposition 3.4, and [Chaput and Maubon](https://doi.org/10.5802/jep.93), §5.2.1, Proposition 5.3. [Bryant](https://arxiv.org/abs/2011.05568v1), §4, gives the half-spin orbit representatives. The ten forms are the quadrics of the pure spinors of Spin(10), which go back to Cartan, *Leçons sur la théorie des spineurs* (1938), and Chevalley, *The Algebraic Theory of Spinors* (1954).

The cubic norm and Jordan adjugate on triples of complex matrices are those of the first Tits construction. See Tits, *Algèbres alternatives, algèbres de Jordan et algèbres de Lie exceptionnelles. I. Construction* (1966), [McCrimmon](https://doi.org/10.1090/S0002-9947-1969-0238916-9), §5, Theorem 6, [Baez and Pumplün](https://arxiv.org/abs/2609.07538v1), §5, equations (10)–(12) and Theorem 11, and [Springer and Veldkamp](https://doi.org/10.1007/978-3-662-12622-6), *Octonions, Jordan Algebras and Exceptional Groups*.

The paper’s mode coordinates, given by the cyclic Fourier transform, use the order-three decomposition of the Albert algebra described by Elduque and Kochetov, §6.4, equation (6.4) of the published version, which is (12) in the arXiv version, and Remark 6.5. On traceless matrices the product is Okubo’s product. Hurwitz’s classification identifies the resulting unital real algebra with the octonions. [Elduque and Kochetov](https://ems.press/journals/rmi/articles/11378) · Okubo’s product in Elduque’s accounts: [§2 of the 2013 survey](https://arxiv.org/abs/1310.5455) and [Example 3.4 and Remark 3.5 of the 2018 survey](https://arxiv.org/abs/1810.09979), which the paper cites · [Springer and Veldkamp, Theorem 1.6.2](https://doi.org/10.1007/978-3-662-12622-6)

The three normal forms in [NormalForm.lean](src/QuantumLoops/Measure/NormalForm.lean) follow the spectral theorem of Loos, *Bounded Symmetric Domains and Jordan Pairs* (1977), [Freudenthal](https://doi.org/10.1007/BF00233101) and [Yokota](https://arxiv.org/abs/0902.0431v1), Lemma 3.8.1, Propositions 3.8.2 and 2.8.2 and Theorem 2.8.3. Yokota’s Theorems 3.1.1 and 3.7.1 identify the compact groups.

[Kim](https://doi.org/10.1063/1.526347), p. 1710, §IV.C, equations (121)–(125) and Figure 8, gives the two extrema of the quartic in a different normalization. For the real form determined by a maximal tripotent in a Jordan triple see [Roos](https://arxiv.org/abs/0801.4076v2), Proposition 3.1, and [Clerc and Neeb](https://doi.org/10.1007/s00031-005-1117-2), Appendix A, (A.3)–(A.4). The trace cubic on the real traceless subspace is [Cartan’s cubic](https://doi.org/10.1007/BF01580289), p. 341, equation (17).

The following Lean packages are earlier AI-generated work of the author. Both Albert algebra dependencies use Apache-2.0. Identifiers beginning PALOMAR are entries of Palomar, a registry of Lean packages. The proofs use [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/1757cc7c89275ab7add4f8bbde4ca7171422bbc4) v1.0.2 ([PALOMAR-2026-11-27-000073](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000073&version=1) version 1, registered at v1.0.0 with the same Lean sources) for the compact first Tits coordinates and their product law. Its dependency [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/10e5ca8ce341a1cb3a812569d3081005a40007c8) v2.0.0 ([PALOMAR-2026-11-27-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=1) version 1; [version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=2) of the same entry registers the later v3.0.1) supplies `Glennie.Albert` and `Glennie.native_diagonalization`. The statement and proof definitions reproduce the octonionic Hermitian matrix definitions and `AlbertCartanForm` from cartan-cubic-planes and adapt its coordinate map. The proof library also adapts its equivalence with `Glennie.Albert`. The dependencies include four Apache-2.0 modules by the Tau Ceti contributors on finite indices, octonions, the Albert algebra and its determinant.

The Tits calculations and coordinates in these dependencies draw on [albert-frame-triple-invariants](https://github.com/macgregor-sudo/albert-frame-triple-invariants/tree/dd06ef5d423a0e4a5d814d2c221e999b98887ee1) ([PALOMAR-2026-09-13-000001](https://palomar-registry.org/entry?id=PALOMAR-2026-09-13-000001&version=1) version 1) and [tight-39-code](https://github.com/macgregor-sudo/tight-39-code/tree/46f01c135aacea9003435e7f1dc99b4a69568e83) ([PALOMAR-2026-10-29-000034](https://palomar-registry.org/entry?id=PALOMAR-2026-10-29-000034&version=1) version 1). The Albert algebra of Hermitian octonionic matrices in albert-sequential-measurements (`Glennie.Albert`) descends from [compact-albert-recognition](https://github.com/macgregor-sudo/compact-albert-recognition/tree/40d3b344180d9ddb78aaa2876873377c1e631515) ([PALOMAR-2026-10-16-000013](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000013&version=1) version 1). [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md) lists the source files, revisions, licences and changes.

Other registered packages by the author, from which no code is taken, are [quaternionic-mub-bound](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3) ([PALOMAR-2026-12-10-000057](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000057&version=1) version 1) on quaternionic mutually unbiased bases, [finite-quantum-memory](https://github.com/macgregor-sudo/finite-quantum-memory/tree/cfa30b0baf15776a75eb6007e1189391b1891b56) ([PALOMAR-2026-12-11-000005](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000005&version=1) version 1) on quantum memory for Jordan measurements, [projective-face-lattices](https://github.com/macgregor-sudo/projective-face-lattices) ([PALOMAR-2026-12-18-000165](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000165&version=1) version 1) and [cartan-cubic-rigidity](https://github.com/macgregor-sudo/cartan-cubic-rigidity) ([PALOMAR-2026-12-20-000130](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000130&version=1) version 1), which reproduces the same octonionic definitions from cartan-cubic-planes.

## Review and verification

OpenAI Codex agents compared the eighteen statements in the Challenge file with the hypotheses and conclusions given in the README and the project description of version 1.0.0. The wording of both was revised for version 1.0.2. Two reviewers also read the Lean definitions and proofs alongside version 1 of the paper, whose numbering version 3 keeps. For example, they checked that the account of Remark 7.7 distinguishes the coordinate formula proved in Lean from its geometric interpretation in the paper. The [reviewed commit](https://github.com/macgregor-sudo/entangled-quantum-loops/commit/68dd91c15998d439111cfc7dbf72d3609df95400), version 1.0.0, has the same Lean code, apart from comments, and the same comparison configuration as this version.

Version 1.0.1, commit [`81731d98337fcb01dcb1898badad871b6e1f6fcd`](https://github.com/macgregor-sudo/entangled-quantum-loops/commit/81731d98337fcb01dcb1898badad871b6e1f6fcd) with tag `v1.0.1`, is registered as [PALOMAR-2026-12-23-000118](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000118&version=1) version 1. It followed version 1 of the paper. Version 1.0.2 differs from it in the comments and the prose, which now use the terms of version 3 of the paper. The Lean code, the comparison configuration and the pinned dependencies are the same.

The [toolchain](lean-toolchain) pins Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib and the remaining dependencies. The local verification uses a cached copy of the pinned Mathlib dependencies. To fetch that cache and build from the repository root, run

```sh
lake exe cache get
lake build EntangledLoops.Solution
lake build
```

[Challenge.lean](src/EntangledLoops/Challenge.lean) deliberately contains one `sorry` for each problem. These eighteen warnings are expected when building the statement file. The solution imports [Definitions.lean](src/EntangledLoops/Definitions.lean), which repeats the definitions in the same order. For example, in a separate file use

```lean
import EntangledLoops.Solution
#print axioms Challenge.EntangledLoops.triangle
```

The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The same query with only `EntangledLoops.Challenge` imported reports `sorryAx`, which is disallowed in a solution.

The [comparison configuration](comparator.json) selects eighteen pairs of declarations. The [workflow](.github/workflows/palomar.yml) pins the verifier, which builds and exports the statements and the solutions separately for the program Comparator. Given its protected configuration and the two exports, the comparison step is

```sh
lake comparator --config protected.json --challenge-from-export challenge.export --solution-from-export solution.export
```

## Authorship and licence

Except for attributed material, the text, mathematics, proofs and Lean code were generated by Anthropic Claude, OpenAI models and Google Gemini and have not been understood without AI interpretation. [ORCID 0009-0003-1734-8054](https://orcid.org/0009-0003-1734-8054)

The software is licensed under [Apache-2.0](LICENSE). The paper text is licensed under CC BY 4.0.
