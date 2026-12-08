# How the Lean code follows the paper, and where it differs

This page lists where the Lean statements and proofs differ from the paper they formalize,
Y. Mori, C. Sintavanuruk and T.-S. Van, *Sharp stationary diffusion approximation for Langevin
dynamics in arbitrary dimension* (manuscript), and why. T.-S. Van, one of the authors, approved
the Lean definitions and statements and their readings; [FROZEN-STATEMENTS.md](FROZEN-STATEMENTS.md)
explains how.

- [Main results](#main-results)
- [Deviations](#deviations): where a Lean statement differs from the paper's statement (21 entries)
- [How the Lean proofs differ from the proofs in the paper](#how-the-lean-proofs-differ-from-the-proofs-in-the-paper)
- [What is outside the scope](#what-is-outside-the-scope)
- [Sources used only as references](#sources-used-only-as-references)

**Deviations and proof routes.** A *deviation* is a deliberate difference between a Lean
statement and the paper: a convention (including Lean's total functions, such as `x / 0 = 0`), the
reading of an ambiguous phrase, a strengthened, specialized or reformulated statement, an explicit
parameter window in place of "small enough", or a change of scope. Entries are counted, not
occurrences, and one entry may group several occurrences or several related choices. Where a Lean
proof takes another route than the paper's proof, or supplies an argument that the paper leaves
out, the difference is described in
[How the Lean proofs differ from the proofs in the paper](#how-the-lean-proofs-differ-from-the-proofs-in-the-paper).
Those differences change no statement and are not counted.

**Source.** The Lean statements were approved against the LaTeX file `main-ndim-projection.tex`
at commit `1f1676ff12724578c019941510e808fe2e15806c` of the authors' manuscript repository (5489
lines, sha256 `04997f957444c9a49553cb142f8b93daf220e8c68e3cdcfb59be19474a7fc142`). Locations are
line ranges of this file (l.464–490), with the LaTeX labels (`thm:selected-stationary-limit`) and
the printed numbers (Theorem 1.3). The printed numbers are computed from the counters of the file:
theorems, propositions, lemmas, definitions, corollaries and remarks share one counter in each
section. Equations are cited by label only, because their printed numbers depend on a style file
that is not part of the source. Quotations are verbatim TeX, with the manuscript's line breaks
replaced by spaces. Later drafts of the manuscript may
number lines differently; the labels are the stable references.

## Main results

| Paper | Lean theorem | Status |
|---|---|---|
| Theorem 1.1 (`thm:intro-weighted-L2`) | [`weighted_L2_approximation`](../StationaryKFP/Frozen/WeightedL2Approximation.lean) | proved |
| Theorem 1.2 (`thm:intro-structure`) | [`projection_structure`](../StationaryKFP/Frozen/ProjectionStructure.lean) | proved |
| Theorem 1.3 (`thm:selected-stationary-limit`) | [`selected_stationary_limit`](../StationaryKFP/Frozen/SelectedStationaryLimit.lean) | proved |
| Theorem 1.4 (`thm:intro-rate`) | [`rate_iff_transport_corrector`](../StationaryKFP/Frozen/RateIffTransportCorrector.lean) | proved |
| Section 1.1: u exists and is unique | [`existsUnique_isCorrectedStationaryDensity`](../StationaryKFP/Frozen/ExistsUniqueIsCorrectedStationaryDensity.lean) | proved |
| Section 1.1: u is positive | [`pos_of_isCorrectedStationaryDensity`](../StationaryKFP/Frozen/PosOfIsCorrectedStationaryDensity.lean) | proved |
| Section 1.1 and Appendix A: ρ exists | [`exists_isKineticStationaryDensity_of_hpDensity`](../StationaryKFP/Frozen/ExistsIsKineticStationaryDensityOfHpDensity.lean) | proved, under the hypothesis `hHP` (deviation 10) |
| Appendix A: the change of variables | [`hpDensity_iff_exists_isKineticStationaryDensity`](../StationaryKFP/Frozen/HpDensityIffExistsIsKineticStationaryDensity.lean) | proved |

The definitions they use are in [`Defs.lean`](../StationaryKFP/Defs.lean). All eight theorems
are proved and depend only on Lean's standard axioms `propext`, `Classical.choice` and
`Quot.sound`. One of them assumes, as the hypothesis `hHP`, the conclusion of Hairer and
Pavliotis's Theorem 3.1, which Lean proves only for constant b (deviations 2 and 10). For
non-constant b, no Lean statement asserts the existence of ρ without that hypothesis. No Lean
file of the project uses `sorry`. Each proved theorem is an instance of a library theorem named in
its entry below.

## Deviations

| # | Location | Kind | Lean statement |
|---|---|---|---|
| 1 | §1.1, l.219–241; Theorem 1.1, l.288–290 | interpretation; strengthened | Theorems 1.1–1.4; `IsKineticStationaryDensity`, `IsCorrectedStationaryDensity` |
| 2 | Definition 3.6, Lemma 3.7, l.1592–1603; Appendix A | reformulated | `weighted_L2_approximation`, `projection_structure`, `rate_iff_transport_corrector` |
| 3 | Theorem 1.1, l.285–303 | reformulated; strengthened | `weighted_L2_approximation` |
| 4 | Theorem 1.1, l.304–305 | interpretation; strengthened | `weighted_L2_approximation` |
| 5 | Theorem 1.2, l.367–396 | reformulated; strengthened | `projection_structure` |
| 6 | Theorem 1.3, l.464–490 | reformulated | `selected_stationary_limit` |
| 7 | Theorem 1.4, l.561–577 | reformulated; interpretation | `rate_iff_transport_corrector` |
| 8 | §1.1, l.232–237 | reformulated | `existsUnique_isCorrectedStationaryDensity` |
| 9 | §1.1, l.235–237 | reformulated | `pos_of_isCorrectedStationaryDensity` |
| 10 | §1.1, l.238–241; Lemma 3.7; Appendix A, l.5427–5434 | reformulated; scope; parameter window | conditional form `exists_isKineticStationaryDensity_of_hpDensity`, `hpDensity_iff_exists_isKineticStationaryDensity` |
| 11 | §1.1, l.117–123; §1.4, l.639–640 | convention | all |
| 12 | §1.1, l.155–166, l.219–231; l.428 | convention | all |
| 13 | l.420–428, l.466–474, l.542–571, l.648–671 | convention; reformulated | Theorems 1.2–1.4 |
| 14 | l.273–280, l.312–315, l.344–348, l.648–652 | convention | Theorems 1.1–1.4 |
| 15 | l.219–231, l.273–278, l.312–348, l.466–489, l.663–671, l.1076–1081 | convention | all |
| 16 | l.291–298, l.369–391, l.476–481, l.565–576, l.641–643, l.2141–2154, l.2295–2298 | convention; parameter window | Theorems 1.1–1.4; library theorems |
| 17 | l.420–426, l.466–489, l.235–236, l.304–305 | convention; interpretation | Theorems 1.1, 1.3; positivity of u |
| 18 | Definition 3.6, l.1592–1597 | convention | `MemSM` |
| 19 | several, listed in the entry | strengthened | library theorems |
| 20 | Lemma 3.1, l.1165–1166, l.1181, l.1203 | reformulated | library theorems |
| 21 | Theorem 8.1, l.4681–4697 | reformulated | library theorems |

### The solution classes and the hypothesis on the kinetic density

1. **Section 1.1, l.219–241 (`eq:stationary-kfp`, `eq:stationary-approx`); Theorem 1.1
   (`thm:intro-weighted-L2`), l.288–290, which Theorems 1.2–1.4 inherit through "Under the
   assumptions of Theorem 1.1".** *Interpretation; strengthened.* Printed:
   `Let $\rho_\infty^\eps$ and $u_\infty^\eps$ be the normalized stationary solutions of \eqref{eq:stationary-kfp} and \eqref{eq:stationary-approx}, respectively.`
   - *Lean:* two solution classes take the place of "the" normalized solutions.
     `IsKineticStationaryDensity b ε ρ` says that ρ is C^∞ on ℝⁿ × ℝⁿ, ℤⁿ-periodic in x, solves
     `eq:stationary-kfp` at every (x, v) with classical derivatives, and has ∫ρ = 1 over
     (0,1)ⁿ × ℝⁿ. `IsCorrectedStationaryDensity b ε u` says that u is C^∞ and ℤⁿ-periodic, solves
     `eq:stationary-approx` at every x, and has ∫u = 1 over (0,1)ⁿ. Neither class asks for a sign.
     Theorems 1.1, 1.2 and 1.4 hold for every ρ in the first class whose centered profile lies in
     𝒮_M (entry 2) and every u in the second; in Theorems 1.1 and 1.2 the constants are uniform
     over the classes. Theorems 1.3 and 1.4 hold for every family of such u (in Theorem 1.4 also
     of such ρ) indexed by ε > 0.
   - *Effect:* for u nothing changes, since the class has exactly one member for each ε > 0
     (entry 8). For ρ the statements are about every normalized smooth solution, of either sign,
     in the class of entry 2. The paper's ρ^ε_∞ is such a solution: it is normalized and smooth
     (l.219–220, l.238–241, l.5429), and its centered profile lies in 𝒮_M by Lemma 3.7 and
     Appendix A. So the Lean statements imply the printed ones without using the uniqueness of ρ,
     which is not formalized. Within this class, the uniqueness of ρ is proved in Lean for
     constant b only (entry 4).
   - *Reason:* the Lean statements need an explicit class. Next to l.232 the paper describes u as
     positive (l.235–236) and ρ as smooth (l.238–239, l.5429). Its kinetic estimates use neither
     the sign nor the uniqueness of ρ. Uniqueness
     enters where the paper identifies its ρ^ε_∞ with M_b for constant b, in the proofs of
     Theorem 1.1 and Proposition 9.1 (l.3738–3741, l.5043–5045; entry 4), and with the rescaled
     invariant density of Hairer and Pavliotis in Appendix A (l.5415–5430). The formalization
     uses classes without a sign, literal to "unique normalized solutions" (l.232); as hypotheses
     they make the theorems stronger.
   - See [`IsKineticStationaryDensity`, `IsCorrectedStationaryDensity`](../StationaryKFP/Defs.lean).

2. **Definition 3.6 (`def:SM`) and Lemma 3.7 (`lem:stationary-kinetic-smoothness`), l.1592–1603;
   Appendix A (`app:weighted-smoothness`), l.5363–5483.** *Reformulated:* a lemma of the paper
   becomes a hypothesis. Printed:
   `For each fixed $0<\eps\leq1$, the functions $\phi_\infty^\eps$, $h^\eps$, and $R_u^\eps$ belong to $\cS_M$.`
   - *Lean:* Theorems 1.1, 1.2 and 1.4 assume `MemSM (centeredProfile b ρ)` for every ρ they
     quantify over (in Theorem 1.4 at every ε > 0 of the family): the centered profile
     φ(x, y) = ρ(x, b(x) + y)/M(y) of `eq:approx-1` lies in 𝒮_M. The paper proves this for its
     ρ^ε_∞ in Appendix A from a theorem of Hairer and Pavliotis. The rest of Lemma 3.7 is proved in
     Lean as the paper proves it (l.1608–1612): the first-order profile f^ε_∞ and the residual
     R^ε_u lie in 𝒮_M, for every smooth periodic density in place of u_ε, and so does
     h^ε = φ^ε_∞ − f^ε_∞ under the hypothesis. Theorem 1.3 concerns u only and has no such
     hypothesis.
   - *Effect:* Theorems 1.1 and 1.2 and the kinetic bounds of Theorem 1.4 are conditional on this
     hypothesis; the H¹ equivalence of Theorem 1.4 involves no ρ. The proofs use neither Appendix A
     nor the Hairer–Pavliotis theorem. That a ρ with this property exists is
     stated in entry 10 only in a conditional form, which is proved: it gives such a ρ at each
     ε > 0 at which the conclusion of Hairer and Pavliotis's Theorem 3.1 holds for b; for
     non-constant b, Lean does not check that conclusion. For constant b, ρ = M_b and u ≡ 1
     satisfy every hypothesis on ρ and u at every ε (`constant_flow_witness`). Under the
     hypothesis every velocity integral in the statements converges and the marginal of ρ is
     smooth, so no value in the statements comes from Lean's conventions for divergent integrals
     (entry 15).
   - *Reason:* 𝒮_M is the class in which the paper's kinetic estimates are carried out (Section 5
     assumes h, R ∈ 𝒮_M, l.2101), and a Lean proof of the Hairer–Pavliotis results would be a
     separate project, comparable in size to this library; it is not attempted here.
   - See [`MemSM`, `centeredProfile`](../StationaryKFP/Defs.lean);
     [`constant_flow_witness`](../StationaryKFP/Examples/ConstantFlow.lean);
     [`memSM_firstOrderProfile`, `memSM_stationaryResidual`](../StationaryKFP/Kinetic/ProfileSmoothness.lean);
     [`MemSM.contDiff_maxwellianProjection`](../StationaryKFP/Kinetic/ProjectionRegularity.lean)
     with [`maxwellianProjection_centeredProfile`](../StationaryKFP/Approximation/Projection.lean).

### The main statements

3. **Theorem 1.1 (`thm:intro-weighted-L2`), l.285–303: the upper and lower bounds.**
   *Reformulated; strengthened.* Printed:
   `Then there exist $C_b,\eps_b>0$ such that, for $0<\eps\leq\eps_b$,` (l.291) and
   `If $b$ is non-constant, then there is also a constant $c_b'>0$ such that, for $0<\eps\leq\eps_b$,`
   (l.297–298).
   - *Lean:* `weighted_L2_approximation`: for 2 ≤ n and every b that is C^∞, ℤⁿ-periodic and
     divergence-free, there are C > 0 and ε₀ > 0 such that, for 0 < ε ≤ ε₀, every ρ and u as in
     entries 1 and 2 satisfy ‖ρ − M_b u‖\_{L²(M_b⁻¹)} ≤ Cε; and if b is not constant, there is
     c > 0 with cε ≤ ‖ρ − M_b u‖\_{L²(M_b⁻¹)} for the same ε, ρ and u. One ε₀ serves both bounds,
     and the constants are chosen after b and before ε, ρ and u.
   - *Effect:* the bounds hold for every pair (ρ, u) in the classes, with constants uniform over
     them. With Lemma 3.7 and Appendix A, which place the paper's ρ^ε_∞ in the class, the
     statement implies `eq:approx-est` and `eq:intro-sharp-rate`.
   - *Reason:* the theorem prints one ε_b for both bounds; the formalization fixes this reading.
   - See [`weighted_L2_approximation`](../StationaryKFP/Frozen/WeightedL2Approximation.lean); library
     form [`exists_weighted_L2_approximation`](../StationaryKFP/Approximation/IntroWeightedL2.lean),
     with the same statement.

4. **Theorem 1.1, l.304–305: constant flows.** *Interpretation; strengthened.* Printed:
   `If $b$ is constant, then $\rho_\infty^\eps=M_b$, $u_\infty^\eps\equiv1$, and the error is identically zero.`
   - *Lean:* the third clause of `weighted_L2_approximation`: if b is constant, then for every
     ε > 0, not only for ε ≤ ε₀, every ρ and u as in entries 1 and 2 satisfy ρ = M_b, u = 1 and
     ρ − M_b u = 0, as equalities of functions.
   - *Effect:* the clause covers every solution in the classes, signed ones included, at every
     ε > 0, so for constant b it is a uniqueness statement. Its conclusion ρ = M_b is stated for
     pairs (ρ, u); since a u exists for every ε > 0 (entry 8), it holds for every ρ in the class.
     The proof uses energy identities instead of the uniqueness of the normalized solutions that
     the printed proof relies on (l.3738–3741); see item 6 of the proof routes.
   - *Reason:* the clause is printed without a range of ε, and every ε > 0 is its natural reading.
   - See [`constant_flow_clause`](../StationaryKFP/Kinetic/ConstantFlowUniqueness.lean).

5. **Theorem 1.2 (`thm:intro-structure`), l.367–396.** *Reformulated; strengthened.* Printed:
   `Under the assumptions of Theorem~\ref{thm:intro-weighted-L2}, there are $C_b,\eps_b>0$ such that the following holds for $0<\eps\leq\eps_b$.`
   - *Lean:* `projection_structure`: there are C > 0 and ε₀ > 0 such that, for 0 < ε ≤ ε₀,
     every ρ and u as in entries 1 and 2, with marginal m(x) = ∫ρ(x, v) dv, satisfy
     ‖∫vρ dv − (Fm − ε∇m)‖\_{L²} ≤ Cε² (`eq:intro-flux`), ‖m − u‖\_{H¹} ≤ Cε with the classical
     gradient of m − u (`eq:intro-projection`), and ‖ρ − M_b m‖\_{L²(M_b⁻¹)} ≤ Cε; and if b is
     not constant, there is c > 0 with cε ≤ ‖ρ − M_b m‖\_{L²(M_b⁻¹)} for every 0 < ε ≤ ε₀ and
     every such ρ.
   - *Effect:* one constant C serves the three upper bounds. The flux bound and the upper bound of
     (b) concern ρ alone but are stated for pairs (ρ, u), together with the bound on m − u; since
     a u exists for every ε > 0 (entry 8), each of them holds for every ρ in the class. The lower
     bound quantifies over ρ alone. Its constant c is chosen before ε, although part (b) is printed
     inside the range `for $0<\eps\leq\eps_b$` of l.370; this is the reading that the convention of
     l.641–643 (constants never depend on ε) fixes. With Lemma 3.7 and Appendix A the statement
     implies the printed theorem.
   - *Reason:* the printed theorem names one pair C_b, ε_b for all its bounds (l.369–370); the
     formalization keeps this form, with one constant C for the three upper bounds, stated in one
     clause over pairs (ρ, u).
   - See [`projection_structure`](../StationaryKFP/Frozen/ProjectionStructure.lean); library form
     [`exists_projection_structure`](../StationaryKFP/Approximation/IntroStructureUnconditional.lean),
     with the same statement.

6. **Theorem 1.3 (`thm:selected-stationary-limit`), l.464–490.** *Reformulated.* Printed:
   `there is exactly one function $u_0\in\cI_b$ that satisfies`
   - *Lean:* `selected_stationary_limit`: there are u₀ and a weak gradient Du₀ with
     `IsSelectedLimit b u₀ Du₀`, that is, u₀ ∈ 𝓘_b, ∫u₀ = 1, and
     `eq:selected-limit-variational` against every first integral; every w with
     `IsSelectedLimit b w Dw` equals u₀ almost everywhere; there are c > 0 and C with
     c ≤ u₀ ≤ C almost everywhere; for every family u(ε) of normalized smooth solutions of
     `eq:stationary-approx`, given at every ε > 0, ‖u(ε) − u₀‖\_{H¹} → 0 as ε → 0⁺, the gradient of
     u(ε) − u₀ being ∇u(ε) − Du₀; and u₀ = 1 almost everywhere if and only if ∫φ ∇·c dx = 0 for
     every first integral φ.
   - *Effect:* the content of the printed theorem, for every admissible b. The printed theorem is
     stated under the assumptions of Theorem 1.1 (l.466), which name both normalized stationary
     solutions (l.288–290); the Lean statement presupposes no kinetic solution. "Exactly one" and
     "u₀ ≡ 1" are read up to Lebesgue-null sets (entry 17), and H¹ functions are carried with their
     weak gradients (entry 13). The convergence is stated for every family of normalized smooth solutions, which
     is the paper's family u^ε_∞ because u is unique (entry 8). κ_b = ∇·c is written out as
     `divergence (acceleration b)`. The letters c and C of the bounds are bound variables, not the
     acceleration c. The theorem has no ρ and no hypothesis on 𝒮_M.
   - *Reason:* H¹ functions are defined only up to null sets; the formalization fixes the
     almost-everywhere reading of "exactly one".
   - See [`selected_stationary_limit`](../StationaryKFP/Frozen/SelectedStationaryLimit.lean); library
     form [`exists_selected_stationary_limit`](../StationaryKFP/Macroscopic/SelectedLimit.lean), with
     the same statement.

7. **Theorem 1.4 (`thm:intro-rate`), l.561–577.** *Reformulated; interpretation.* Printed:
   `Under the assumptions of Theorem~\ref{thm:intro-weighted-L2}, let $u_0$ be the profile selected in Theorem~\ref{thm:selected-stationary-limit}.`
   - *Lean:* `rate_iff_transport_corrector` takes any u₀ with a weak gradient Du₀ such that
     `IsSelectedLimit b u₀ Du₀`, and any family u(ε) of normalized smooth solutions of
     `eq:stationary-approx` given at every ε > 0. It states: there is C with
     ‖u(ε) − u₀‖\_{H¹} ≤ Cε for all sufficiently small ε > 0 if and only if some χ ∈ H¹ solves
     b·∇χ = Gu₀ in the weak sense of `eq:weak-operators`, tested against every H¹ function
     (`IsTransportCorrector`); and if such a χ exists, then for every family ρ(ε) of normalized
     smooth solutions of `eq:stationary-kfp`, given at every ε > 0 with centered profile in 𝒮_M,
     there is C with ‖ρ(ε) − M_b u₀‖\_{L²(M_b⁻¹)} ≤ Cε for all sufficiently small ε > 0, and, if b
     is not constant, there is c > 0 with cε ≤ ‖ρ(ε) − M_b u₀‖\_{L²(M_b⁻¹)} for all sufficiently
     small ε > 0.
   - *Effect:* u₀ is characterized by its defining property instead of by reference to
     Theorem 1.3. By the uniqueness clause of Theorem 1.3 every such u₀ is the selected profile up
     to a null set. Two pairs (u₀, Du₀) with `IsSelectedLimit` that agree almost everywhere satisfy
     the same clauses, since u₀ and Du₀ enter them only through integrals and norms (an arbitrary
     change on a null set may break the pointwise periodicity that `IsSelectedLimit` requires).
     Theorem 1.3 also provides such a pair for every admissible b. The H¹ equivalence involves no
     ρ; only the kinetic bounds quantify over families ρ, with the 𝒮_M property. "O(ε)" is a bound for all sufficiently small
     ε > 0, the sense in which the proof of Theorem 8.1 uses it (l.4817–4818). "Sharp" is read as
     a lower bound of the same order, stated under the corrector condition as printed; the
     unconditional lower bound `eq:intro-kinetic-lower` of Proposition 9.1 is a library theorem
     (entry 19). The constants and the range of ε are chosen after u₀ and the families. The
     families must be admissible at every ε > 0: for u this is no restriction (entry 8); for ρ it
     asks for the 𝒮_M property at every ε > 0, beyond the range 0 < ε ≤ 1 of Lemma 3.7 but as
     Appendix A derives it for each fixed ε > 0 (l.5432), so the paper's family qualifies.
   - *Reason:* the formalization fixes these readings of "O(ε)" and "sharp", and states the
     hypothesis on u₀ explicitly so that the theorem is self-contained.
   - See [`rate_iff_transport_corrector`](../StationaryKFP/Frozen/RateIffTransportCorrector.lean);
     library form [`rate_iff_exists_isTransportCorrector`](../StationaryKFP/Approximation/IntroRate.lean),
     with the same statement; [`IsSelectedLimit.ae_eq`](../StationaryKFP/Macroscopic/SelectedLimit.lean).

8. **Section 1.1, l.232–237: existence and uniqueness of u.** *Reformulated.*
   Printed: `Both problems have unique normalized solutions for each $\eps>0$.`
   - *Lean:* `existsUnique_isCorrectedStationaryDensity`: for 2 ≤ n, every b that is C^∞,
     ℤⁿ-periodic and divergence-free, and every ε > 0, there is exactly one u with
     `IsCorrectedStationaryDensity b ε u`.
   - *Effect:* this is the half of l.232 about u, with the smoothness of l.236–237. Uniqueness
     holds among all normalized smooth periodic solutions of either sign, as l.232 states it
     (l.235–236, read alone, give uniqueness among positive solutions). Uniqueness among H¹ weak
     solutions of mass one, the second claim of Lemma 4.2 (`lem:resolvent`, l.1998–1999), is the
     separate library theorem `ae_eq_of_weakTransport_eq_mul_weakDiffusion`. The hypotheses
     2 ≤ n and ∇·b = 0 are kept as in the paper but are not used. The remark that the operator is
     uniformly elliptic (l.233–234) has no Lean counterpart.
   - *Reason:* the formalization splits the sentence of l.232 and its justification (l.233–241)
     into three statements: this one, the positivity of u (entry 9) and the existence of ρ
     (entry 10), which is now stated only in its conditional form.
   - See [`existsUnique_isCorrectedStationaryDensity`](../StationaryKFP/Frozen/ExistsUniqueIsCorrectedStationaryDensity.lean);
     library form [`IsCorrectedStationaryDensity.existsUnique`](../StationaryKFP/Macroscopic/StationaryExistence.lean),
     with the same statement;
     [`ae_eq_of_weakTransport_eq_mul_weakDiffusion`](../StationaryKFP/Macroscopic/ResolventEstimateH1.lean).

9. **Section 1.1, l.235–237: positivity of u.** *Reformulated.* Printed:
   `The Krein--Rutman theorem and the strong maximum principle then give a unique normalized positive solution, and elliptic regularity shows that it is smooth.`
   - *Lean:* `pos_of_isCorrectedStationaryDensity`: for every ε > 0, every u with
     `IsCorrectedStationaryDensity b ε u` satisfies u(x) > 0 at every point x.
   - *Effect:* "positive" is read as positive at every point, and it is asserted for every
     normalized smooth solution. Since l.232 says that the normalized solution is unique, the
     solution that the printed argument constructs is the only one, so this is what l.232–237 say
     together; with entry 8 it is the printed "unique normalized positive solution". The
     hypotheses 2 ≤ n and ∇·b = 0 are kept but not used; the library form does not have them. The
     proof uses neither the Krein–Rutman theorem nor the strong maximum principle nor elliptic
     regularity (item 1 of the proof routes).
   - *Reason:* the formalization states positivity separately, so that the statement of entry 8
     asserts no sign.
   - See [`pos_of_isCorrectedStationaryDensity`](../StationaryKFP/Frozen/PosOfIsCorrectedStationaryDensity.lean);
     library form [`IsCorrectedStationaryDensity.pos`](../StationaryKFP/Macroscopic/Positivity.lean).

10. **Section 1.1, l.238–241; Lemma 3.7 (`lem:stationary-kinetic-smoothness`), l.1599–1603;
    Appendix A (`app:weighted-smoothness`), l.5427–5434: existence of ρ.** *Reformulated; scope;
    parameter window.* Printed:
    `For \eqref{eq:stationary-kfp}, existence and uniqueness of smooth solutions follow from~\cite{HairerPavliotisPeriodicHomogenization2004}, as explained in Appendix~\ref{app:weighted-smoothness}.`
    - *Lean:* no Lean statement asserts that, for 2 ≤ n, every admissible b and every ε > 0, there
      is ρ with `IsKineticStationaryDensity b ε ρ` and `MemSM (centeredProfile b ρ)`. This
      conclusion is stated only in the conditional form below, under one more hypothesis.
    - *Effect:* existence only, and only under that hypothesis. Neither the uniqueness of the
      normalized kinetic solution (l.232, l.238–241, l.5430) nor ρ ≥ 0 is stated, so the
      statement is weaker than the paper's claim, which concerns the unique invariant probability
      density. It is stated for every ε > 0, as Appendix A argues (l.5432), rather than for the
      range 0 < ε ≤ 1 of Lemma 3.7. For constant b the hypothesis holds at every ε > 0, as Lean
      proves (`exists_hpDensity_const`), and `constant_flow_witness` exhibits ρ = M_b. For
      non-constant b, Lean proves that the class of ρ in Theorems 1.1, 1.2 and 1.4 is nonempty if
      the conclusion of Hairer and Pavliotis's Theorem 3.1 holds for that b, and does not prove
      that conclusion.
    - *Reason:* the paper derives uniqueness from the uniqueness of an invariant probability
      measure, a result of Hairer and Pavliotis (l.5427–5430), while the class of the statement
      admits signed solutions, so uniqueness in this class at every ε > 0 would go beyond the
      argument of the paper. The formalization states existence only and asserts no sign. The
      results of Hairer and Pavliotis are not formalized (entry 2), and the formalization takes
      the conclusion of their Theorem 3.1 as a hypothesis of the existence statement. An earlier
      version of the formalization stated the existence without this hypothesis and left it
      unproved; that statement was withdrawn, so that no statement is left unproved.
    - *Conditional form:* `exists_isKineticStationaryDensity_of_hpDensity` has this conclusion under
      one more hypothesis. It states the conclusion of Theorem 3.1 of Hairer and Pavliotis (J. Stat.
      Phys. 117 (2004), p. 267) for the drift b, with τ = ε and σ = √(2ε) as in Appendix A
      (l.5392–5398), written as a partial differential equation in their variables: a smooth
      function ρ_HP, ℤⁿ-periodic in x and of total mass one, solves the stationary forward equation
      of their generator, and e^{δ|ξ|²/2} ρ_HP lies in their Schwartz space for every δ ∈ (0, 2σ⁻²).
      Their Schwartz space is that of 𝕋ⁿ × ℝⁿ, with derivatives in x and ξ jointly, as the
      derivation in Appendix A uses (l.5460–5462): every derivative of order k, times (1 + |ξ|)^N,
      is bounded uniformly in x, with a constant for each δ, k and N. Neither the positivity nor the
      uniqueness of ρ_HP is assumed. `hpDensity_iff_exists_isKineticStationaryDensity` states that this hypothesis
      holds exactly when `eq:stationary-kfp` has a normalized smooth solution ρ such that, for every
      ν ∈ (0, 1), every derivative of e^{ν|v|²/2} ρ, in x and v jointly, decays faster than every
      power of |v|, uniformly in x; the two correspond by ρ(x, v) = ε^{n/2} ρ_HP(x, √ε v) and ν = δε
      (l.5415–5450). The appendix uses the direction from the hypothesis to ρ, with one
      ν ∈ (1/2, 1) (l.5442); the converse is an addition of the formalization. Both statements are
      proved, each as one application of a library theorem with
      the same statement (item 5 of the proof routes), using only the standard axioms. The first
      proves the implication from the hypothesis, not the hypothesis.
    - See [`exists_isKineticStationaryDensity_of_hpDensity`](../StationaryKFP/Frozen/ExistsIsKineticStationaryDensityOfHpDensity.lean),
      library form [`exists_isKineticStationaryDensity_memSM_of_hpDensity`](../StationaryKFP/Kinetic/HPConditional.lean);
      [`hpDensity_iff_exists_isKineticStationaryDensity`](../StationaryKFP/Frozen/HpDensityIffExistsIsKineticStationaryDensity.lean),
      library form [`hpDensity_iff_exists_gaussianWeighted`](../StationaryKFP/Kinetic/HPCorrespondence.lean);
      [`exists_hpDensity_const`](../StationaryKFP/Examples/HPConstantFlow.lean);
      [`constant_flow_witness`](../StationaryKFP/Examples/ConstantFlow.lean).

### Conventions

11. **Section 1.1, l.117–123; Section 1.4 (`sec:notation`), l.639–640: the torus, ℝⁿ and the
    flow.** *Convention.* Printed:
    `Recall that the position $x$ is in the $n$-dimensional torus $\T^n \defeq \R^n / \Z^n$, and the velocity $v$ is in $\R^n$.`
    - *Lean:* ℝⁿ is `Vec n`, Mathlib's `EuclideanSpace ℝ (Fin n)`, with the Euclidean norm and
      inner product. Coordinates are indexed by `Fin n` = {0, …, n − 1}, so the paper's
      x₁, …, xₙ are `x 0`, …, `x (n-1)`. The dimension is a natural number with the hypothesis
      2 ≤ n. A function on 𝕋ⁿ is a ℤⁿ-periodic function on ℝⁿ (`IsPeriodic`), and a function on
      𝕋ⁿ × ℝⁿ is a function on ℝⁿ × ℝⁿ that is periodic in x (`IsPeriodicInPosition`). Integrals
      over 𝕋ⁿ are integrals over the open unit cube (0,1)ⁿ with Lebesgue measure (`torusVolume`),
      and integrals over 𝕋ⁿ × ℝⁿ are over (0,1)ⁿ × ℝⁿ (`phaseVolume`). b ∈ C^∞(𝕋ⁿ;ℝⁿ) is the pair
      of hypotheses `ContDiff ℝ ∞ b` (smooth; `∞` is not the analytic class) and `IsPeriodic b`;
      ∇·b = 0 is required at every point; "b is constant" is `∃ b₀, ∀ x, b x = b₀`.
    - *Effect:* none; this is an equivalent model of the torus. The cube has volume 1, as
      |𝕋ⁿ| = 1 at l.640, and it carries the same measure as the half-open cell [0,1)ⁿ, a
      fundamental domain of ℤⁿ.
    - See [`Vec`, `IsPeriodic`, `IsPeriodicInPosition`, `torusVolume`, `phaseVolume`](../StationaryKFP/Defs.lean);
      [`volume_unitCube`](../StationaryKFP/Torus/Basic.lean);
      [`torusVolume_eq_restrict_cell`, `isAddFundamentalDomain_cell`](../StationaryKFP/Torus/Lattice.lean).

12. **Section 1.1, l.155–166 and l.219–231; l.428: derivatives and operators.** *Convention.*
    Printed:
    `Here, $D_xb$ is the $n\times n$ matrix of partial derivatives of $b$, with entries $(D_xb)_{ij}=\partial_{x_j}b_i$.`
    - *Lean:* all derivatives are Fréchet derivatives. ∇ is Mathlib's gradient,
      `divergence F x` is Σᵢ ∂ᵢFᵢ(x), and Δ is Mathlib's Laplacian. The acceleration
      c = (D_x b) b is `acceleration b x`, the derivative of b at x in the direction b(x);
      F = b − εc is `correctedDrift b ε`; κ_b = ∇·c is written out where it is used. The
      operators of `eq:stationary-kfp` and `eq:stationary-approx` (`stationaryKFPOperator`,
      `stationaryCorrectedOperator`) apply these operations in the printed divergence form, and
      the equations are required at every point.
    - *Effect:* none. The coordinate formulas are lemmas (`gradient_apply`, `laplacian_eq_sum`).
    - See [`divergence`, `acceleration`, `correctedDrift`, `stationaryKFPOperator`, `stationaryCorrectedOperator`](../StationaryKFP/Defs.lean);
      [`gradient_apply`, `laplacian_eq_sum`](../StationaryKFP/Calculus/Coordinates.lean).

13. **`eq:first-integral-space`, l.420–428; `eq:selected-limit-variational`, l.466–474;
    `eq:limiting-residual` and `eq:limit-transport-corrector`, l.542–553; Theorem 1.4,
    l.569–571; Section 1.4, l.648–671 (`eq:weak-operators`): H¹(𝕋ⁿ), first integrals and the
    H⁻¹ equation.** *Convention; reformulated.* Printed:
    `$\chi\in H^1(\T^n)$, with the equation understood in $H^{-1}(\T^n)$.`
    - *Lean:* an element of H¹(𝕋ⁿ) is a pair (w, Dw) with `IsPeriodicH1With w Dw`: w and Dw are
      ℤⁿ-periodic and square integrable on the cell, and Dw is the weak gradient of w on ℝⁿ
      (`HasWeakGradient`, tested against smooth compactly supported functions). 𝓘_b is
      `IsFirstIntegral b φ Dφ` (φ ∈ H¹ and b·Dφ = 0 almost everywhere), and
      `IsSelectedLimit b u₀ Du₀` says u₀ ∈ 𝓘_b, ∫u₀ = 1 and `eq:selected-limit-variational`. The
      equation b·∇χ = Gu₀ in H⁻¹ is `IsTransportCorrector b u₀ Du₀ χ`:
      −∫χ b·∇φ = −∫(∇u₀ + cu₀)·∇φ for every H¹ pair (φ, Dφ), with the two weak operators of
      `eq:weak-operators`; the operator G and the H⁻¹ norm do not occur in the main statements.
      The H¹ norm takes the gradient as an argument: ∇u(ε) − Du₀ in Theorems 1.3 and 1.4, and
      the classical gradient of m − u in Theorem 1.2.
    - *Effect:* none. Weak gradients are unique almost everywhere, so no statement depends on the
      chosen gradient, and a C¹ periodic function with its classical gradient belongs to this
      space; in Theorem 1.2 the marginal m is smooth (entry 2).
    - *Reason:* Mathlib has no Sobolev space on the torus; carrying the gradient keeps H¹(𝕋ⁿ)
      elementary. The formalization fixes this reading of H¹(𝕋ⁿ) and of the H⁻¹ equation.
    - See [`HasWeakGradient`, `IsPeriodicH1With`, `IsFirstIntegral`, `IsSelectedLimit`, `IsTransportCorrector`](../StationaryKFP/Defs.lean);
      [`HasWeakGradient.ae_eq`, `IsPeriodicH1With.grad_ae_eq_of_ae_eq`](../StationaryKFP/Torus/H1Basics.lean);
      [`isPeriodicH1With_gradient`](../StationaryKFP/Torus/H1.lean).

14. **l.273–280 (the weighted norm); l.312–315 (the marginal); l.344–348 (the flux); Section 1.4,
    l.648–652 (the H¹ norm): norms and velocity moments.** *Convention.* Printed:
    `\|\Psi\|_{L^2(M_b^{-1})}^2 :=\int_{\T^n\times\R^n} \frac{|\Psi(x,v)|^2}{M_b(x,v)}\,dx\,dv.`
    - *Lean:* `weightedL2Norm b Ψ` is the L² norm of Ψ for the measure M_b⁻¹ dx dv on
      (0,1)ⁿ × ℝⁿ, the norm itself rather than its square; `torusL2Norm` is the norm of L²(𝕋ⁿ),
      and `h1Norm w Dw` is (‖w‖²_{L²} + ‖Dw‖²_{L²})^{1/2}. These norms take values in [0, ∞]
      (Mathlib's `eLpNorm`), with the value ∞ for a function outside L², like the printed
      integral. A bound Cε is written `ENNReal.ofReal (C * ε)`. The marginal and the flux are
      Bochner integrals in v (`marginal`, `flux`).
    - *Effect:* none. An upper bound also asserts that the norm is finite. A lower bound
      `ENNReal.ofReal (c * ε) ≤ ‖·‖` would hold trivially for an infinite norm, but every lower
      bound in the statements comes with an upper bound that makes the norm finite at the same ε:
      on the same range in Theorems 1.1 and 1.2 (in Theorem 1.2 through the u of entry 8), and in
      Theorem 1.4 for all sufficiently small ε, where both of its eventual bounds hold.
    - See [`weightedL2Norm`, `inverseMaxwellianMeasure`, `torusL2Norm`, `h1Norm`, `marginal`, `flux`](../StationaryKFP/Defs.lean);
      [`weightedL2Norm_localEquilibrium`](../StationaryKFP/Examples/DefinitionChecks.lean), the
      check that ‖M_b a‖\_{L²(M_b⁻¹)} = ‖a‖\_{L²}.

15. **Lean's total functions: the integrals of l.312–348, the normalizations (l.219–220) and the
    pairings of l.466–489 and l.663–671; the derivatives of l.219–231; the divisions of
    `eq:approx-1` (l.1076–1081) and of the weight M_b⁻¹ (l.273–278).** *Convention.* Printed:
    `\phi_\infty^\eps(x,y) =\frac{\rho_\infty^\eps(x,b(x)+y)}{M(y)}.`
    - *Lean:* the Bochner integral of a non-integrable function is 0, the derivative of a function
      at a point where it is not differentiable is 0, and x / 0 = 0.
    - *Effect:* none of these values occurs in the statements. A normalization ∫ρ = 1 or ∫u = 1
      forces integrability. Under the hypothesis of entry 2 every velocity integral in the
      statements converges and the marginal is smooth. The integrals in `HasWeakGradient`,
      `IsSelectedLimit`, `IsTransportCorrector` and the criterion of Theorem 1.3 integrate products
      of H¹ functions and their gradients with one another, with bounded smooth coefficients or
      with smooth compactly supported test functions, so they converge as well. Every derivative
      in the statements is taken of a smooth function (b, c, ρ, u, the marginal). M and M_b are
      positive, so the centered profile and the weight M_b⁻¹ never divide by zero, and the factor
      ε⁻¹ of `eq:stationary-kfp` occurs only under the hypothesis ε > 0.
    - See [`integrable_fiber_mul_maxwellian`, `integrable_fiber_mul_maxwellian_smul`](../StationaryKFP/Kinetic/SMBridges.lean);
      [`maxwellian_pos`](../StationaryKFP/Gaussian/Basic.lean).

16. **Constants and ranges of ε: Theorem 1.1, l.291 and l.297–298; Theorem 1.2, l.369–370 and
    l.390–391; Theorem 1.3, l.476–481; Theorem 1.4, l.565–576; Section 1.4, l.641–643;
    Proposition 5.1, l.2141–2154; Lemma 5.3, l.2295–2298.**
    *Convention; parameter window.* Printed:
    `Constants such as $C_b$, $c_b'$, and $\underline c_b$ depend only on $n$ and finitely many derivatives of $b$.`
    - *Lean:* Theorems 1.1 and 1.2 keep the printed window: the constants C, ε₀ and c exist once n
      and b are fixed, and the bounds hold for every 0 < ε ≤ ε₀. In Theorem 1.4, "O(ε)" and the
      sharpness are bounds for all sufficiently small ε > 0 (`∀ᶠ ε in 𝓝[>] 0`), with constants
      chosen after u₀ and the families (entry 7). In Theorem 1.3, "as ε → 0" is a limit as
      ε → 0⁺ (`𝓝[>] 0`). The families ε ↦ u^ε_∞ and ε ↦ ρ^ε_∞ are functions of a real ε that are
      required to be solutions at every ε > 0; their values at ε ≤ 0 play no role. The dependence
      of the constants "only on n and finitely many derivatives of b" is not expressed: each
      statement is about one fixed b. In the library forms of Proposition 5.1 and Lemma 5.3, whose
      printed statements introduce the pair (h, R) before ε (l.2143–2154, l.2297–2298), the
      constants and ε_b are chosen first, following the convention of l.641–643, then ε, then
      every pair that satisfies `eq:stationary-pair-hypotheses` at that ε.
    - *Effect:* none for a fixed flow. Nothing is claimed uniformly over families of flows, which
      the paper itself does not claim for c_b' and ε_b (l.3720–3724). A bound for all
      sufficiently small ε > 0 is equivalent to a bound on some window 0 < ε ≤ ε₀.
    - See [`exists_stationary_kinetic_stability'`, `exists_basic_stationary_macro_micro'`](../StationaryKFP/Kinetic/KineticStabilityUnconditional.lean).

17. **`eq:first-integral-space`, l.420–426; Theorem 1.3, l.466–467, l.475 and l.483–489;
    Section 1.1, l.235–236; Theorem 1.1, l.304–305: almost everywhere and pointwise.**
    *Convention; interpretation.* Printed:
    `This function is bounded above and away from zero almost everywhere.`
    - *Lean:* "almost everywhere" refers to Lebesgue measure on all of ℝⁿ: b·Dφ = 0 almost
      everywhere in `IsFirstIntegral`, and in Theorem 1.3 the uniqueness of u₀, its bounds and
      "u₀ ≡ 1" hold almost everywhere. Statements about the smooth u and ρ hold at every point:
      the equations, the positivity u(x) > 0, and the identities ρ = M_b and u = 1 of the
      constant-flow clause.
    - *Effect:* none. For periodic functions, almost everywhere on ℝⁿ is the same as almost
      everywhere on the cell, and the pointwise conclusions imply the almost-everywhere ones.
    - See [`ae_iff_ae_torus_of_periodic`, `ae_eq_iff_ae_eq_torus`](../StationaryKFP/Examples/DefinitionChecks.lean).

18. **Definition 3.6 (`def:SM`), l.1592–1597: the class 𝒮_M.** *Convention.* Printed:
    `We write $\cS_M$ for the set of all $f\in C^\infty(\T^n\times\R^n)$ such that $(1+|y|)^N\partial_x^\alpha\partial_y^\beta f\in\cH$ for every $N\geq0$ and all multi-indices $\alpha,\beta$.`
    - *Lean:* `MemSM f` says that f is C^∞ on ℝⁿ × ℝⁿ and periodic in x, and that
      (1 + |y|)^N ‖D^k f(x, y)‖ lies in 𝓗 = L²(M(y) dx dy) (`gaussianPhaseMeasure`) for all
      natural numbers N and k, where D^k f is the k-th Fréchet derivative in (x, y) jointly and
      ‖·‖ its operator norm.
    - *Effect:* the two classes coincide. Each mixed partial derivative of total order k is D^k f
      applied to unit coordinate vectors, so it is bounded by ‖D^k f‖; conversely, ‖D^k f‖ is at
      most a constant times the sum of the finitely many mixed partial derivatives of order k; and
      natural N suffice, since (1 + |y|)^N increases with N. This equivalence is argued here, not
      proved in Lean; no Lean statement uses the multi-index form.
    - *Reason:* Mathlib states higher derivatives through iterated Fréchet derivatives.
    - See [`MemSM`, `gaussianPhaseMeasure`](../StationaryKFP/Defs.lean).

### Library theorems

19. **Section 1.1, l.120–123 with l.232–237; `eq:T-decomposition`, l.1130–1153; Theorem 4.1
    (`thm:stationary-bounds`), l.1640–1659; Lemma 4.2 (`lem:resolvent`), l.1988–1997;
    `eq:corrector-coercivity`, l.3651–3663; Lemma 5.3 (`lem:basic-stationary-macro-micro`),
    l.2295–2306; Lemma 5.4 (`lem:smooth-microscopic-x-regularity`), l.2486–2489; Lemma 7.1
    (`lem:limit-uniqueness`), l.3835–3843; Theorem 8.1 (`thm:limit-corrector-rate`), l.4698–4704;
    Proposition 9.1 (`prop:kinetic-limit`), l.4980–4986; `eq:gaussian-linear-pair` and
    `eq:gaussian-quadratic-pair`, l.2228–2261; `eq:g-stationary-pointwise`, l.3277–3302; Lemma 6.6
    (`lem:stationary-identities`), l.3599–3623: library theorems without unused hypotheses or with
    more general inputs.** *Strengthened.* Printed:
    `For $n=1$, the divergence-free condition forces $b$ to be constant. We therefore assume $n\geq2$ throughout the paper.`
    - *Lean:* library theorems keep only the hypotheses their proofs use, and some take more
      general inputs than the paper's. These are examples; the list is not complete:
      - the facts of Section 1.1 about u hold for every smooth periodic b and every ε > 0, without
        2 ≤ n and ∇·b = 0 (`exists_isCorrectedStationaryDensity`,
        `IsCorrectedStationaryDensity.pos`, `IsCorrectedStationaryDensity.unique`);
      - `eq:T-decomposition` holds for every C¹ field b (`transportOperator_eq_decomposition`);
      - the bounds of Theorem 4.1, the estimate `eq:limit-H1-resolvent` of Lemma 4.2 and
        `eq:corrector-coercivity` hold for every ε > 0 with one set of constants, not only for
        0 < ε ≤ 1 (`exists_stationary_bounds`, `exists_h1Norm_le_mul_hMinusOneNorm_h1`,
        `exists_kineticCorrector_two_sided_bounds`);
      - `eq:basic-macro-resolvent` of Lemma 5.3, printed for 0 < ε ≤ ε_b and h, R ∈ 𝒮_M, holds for
        every ε > 0, with one constant, and without R ∈ 𝒮_M
        (`exists_torusL2Norm_maxwellianProjection_add_le'`);
      - Lemma 5.4 holds without the mass condition, ∇·b = 0 and 2 ≤ n
        (`sum_integral_positionPartial_sub_maxwellianProjection_sq_le`);
      - Lemma 7.1 holds without ∇·b = 0 and 2 ≤ n (`IsSelectedLimit.ae_eq_of_ae_bounds`);
      - the rate criterion `eq:first-order-rate-criterion` holds for every first integral u₀ of
        mass one, not only for the selected profile
        (`exists_h1Norm_sub_le_iff_exists_isTransportCorrector`);
      - the lower bound `eq:intro-kinetic-lower` holds with u₀ replaced by any function in
        L²(𝕋ⁿ) (`exists_ofReal_mul_add_le_weightedL2Norm_sub_localMaxwellian_mul`);
      - the pairing bounds `eq:gaussian-linear-pair` and `eq:gaussian-quadratic-pair`, printed for
        smooth polynomial weights, hold for every measurable weight with the same growth bound
        (`abs_integral_linear_pair_le`, `abs_integral_quadratic_pair_le`);
      - the pointwise bounds `eq:g-stationary-pointwise`, `eq:gy-stationary-pointwise` and
        `eq:gx-stationary-pointwise`, printed for the corrector of the stationary solution, hold
        for the corrector of every C² function, with one constant
        (`exists_kineticCorrector_pointwise_le`);
      - the identities of Lemma 6.6, printed for the stationary kinetic density, hold for every
        real ε and every ρ whose centered profile lies in 𝒮_M, without the kinetic equation or the
        mass of ρ, for every corrected stationary density u at that ε (`stationary_identities`).
    - *Effect:* none on the main statements, which keep every printed hypothesis. The stronger
      forms are available in the library.
    - See [`exists_isCorrectedStationaryDensity`](../StationaryKFP/Macroscopic/StationaryExistence.lean);
      [`IsCorrectedStationaryDensity.pos`, `IsCorrectedStationaryDensity.unique`](../StationaryKFP/Macroscopic/Positivity.lean);
      [`transportOperator_eq_decomposition`](../StationaryKFP/Approximation/TransportIdentities.lean);
      [`exists_stationary_bounds`](../StationaryKFP/Macroscopic/StationaryBounds.lean);
      [`exists_h1Norm_le_mul_hMinusOneNorm_h1`](../StationaryKFP/Macroscopic/ResolventEstimateH1.lean);
      [`exists_kineticCorrector_two_sided_bounds`](../StationaryKFP/Approximation/CorrectorTwoSidedBound.lean);
      [`exists_torusL2Norm_maxwellianProjection_add_le'`](../StationaryKFP/Kinetic/KineticStabilityUnconditional.lean);
      [`sum_integral_positionPartial_sub_maxwellianProjection_sq_le`](../StationaryKFP/Kinetic/MicroscopicXRegularity.lean);
      [`IsSelectedLimit.ae_eq_of_ae_bounds`](../StationaryKFP/Macroscopic/LimitUniqueness.lean);
      [`exists_h1Norm_sub_le_iff_exists_isTransportCorrector`](../StationaryKFP/Macroscopic/LimitCorrectorRate.lean);
      [`exists_ofReal_mul_add_le_weightedL2Norm_sub_localMaxwellian_mul`](../StationaryKFP/Approximation/KineticLimit.lean);
      [`abs_integral_linear_pair_le`, `abs_integral_quadratic_pair_le`](../StationaryKFP/Gaussian/PolynomialEstimates.lean);
      [`exists_kineticCorrector_pointwise_le`](../StationaryKFP/Approximation/CorrectorPointwise.lean);
      [`stationary_identities`](../StationaryKFP/Approximation/StationaryIdentities.lean).

20. **Lemma 3.1 (`lem:T-structure`), l.1181 and l.1203; l.1165–1166: identities "whenever the
    integrations by parts are justified".** *Reformulated.* Printed:
    `Since $L^*M=0$, integration against $M$ gives $\Pi Lf=0$ whenever the integrations by parts are justified.`
    - *Lean:* the library states these identities with explicit hypotheses: integrability in the
      velocity variable for ΠLf = 0 (`maxwellianProjection_ornsteinUhlenbeck`); for the velocity
      moments of 𝒯f (`eq:T-polynomial-moment`), a domination hypothesis on f and its first
      derivative (`maxwellianProjection_mul_transportOperator`), which a lemma discharges on 𝒮_M
      (`MemSM.exists_iteratedFDeriv_le`), with any C¹ weight P(y) that grows at most polynomially
      together with its derivative in place of the printed polynomial (l.1203); and the integrability conditions of l.1181 for
      `eq:T-adjoint` and `eq:T-symmetric-part` (`integral_transportOperator_mul`,
      `integral_transportOperator_mul_self`).
    - *Effect:* none on the main statements: every use lies in 𝒮_M or concerns polynomials in y
      with smooth coefficients, where the hypotheses hold. Lean needs them explicitly because the
      integral of a non-integrable function is 0 (entry 15).
    - See [`maxwellianProjection_ornsteinUhlenbeck`](../StationaryKFP/Gaussian/IntegrationByParts.lean);
      [`maxwellianProjection_mul_transportOperator`](../StationaryKFP/Approximation/TransportMoments.lean);
      [`MemSM.exists_iteratedFDeriv_le`](../StationaryKFP/Kinetic/FiberDomination.lean);
      [`integral_transportOperator_mul`](../StationaryKFP/Approximation/TransportAdjoint.lean);
      [`integral_transportOperator_mul_self`](../StationaryKFP/Approximation/TransportCompact.lean).

21. **Theorem 8.1 (`thm:limit-corrector-rate`), `eq:rate-functional` and
    `eq:rate-functional-equivalence`, l.4681–4697: the rate functional.** *Reformulated.* Printed:
    `Then $\fK_b(\eps)\to0$ as $\eps\to0$, and for every $0<\eps\leq1$,`
    - *Lean:* the rate functional 𝔎_b(ε), an infimum over correctors, is not defined; its claims
      are proved for competitors. The upper bound of `eq:rate-functional-equivalence` holds for
      every competitor χ ∈ V, together with `eq:approximate-transport-rate` for every χ ∈ H¹
      (`exists_h1Norm_sub_le_of_approximate_corrector`); the lower bound comes from the competitor
      χ_ε = (u_ε − u₀)/ε (`exists_competitor_le_mul_h1Norm_sub`); and 𝔎_b(ε) → 0 holds through
      competitors whose values tend to 0 (`IsSelectedLimit.exists_tendsto_competitor`). The bounds
      hold for every ε > 0 and every first integral u₀ of mass one; the convergence is stated for
      the selected profile.
    - *Effect:* none on the main statements, which do not involve 𝔎_b. Each claim of Theorem 8.1
      about 𝔎_b follows from the competitor forms.
    - See [`exists_h1Norm_sub_le_of_approximate_corrector`, `exists_competitor_le_mul_h1Norm_sub`](../StationaryKFP/Macroscopic/LimitCorrectorRate.lean);
      [`IsSelectedLimit.exists_tendsto_competitor`](../StationaryKFP/Macroscopic/SelectedLimitRate.lean).

## How the Lean proofs differ from the proofs in the paper

The Lean proofs of Theorems 1.1–1.4 follow the arguments of the paper: Theorem 1.2 through
Sections 3–6 (Proposition 6.5, Lemma 6.6 and the bounds of the corrector, l.3665–3725),
Theorem 1.1 from `eq:intro-splitting` and Theorem 1.2 (l.3727–3742), Theorem 1.3 through Lemma 7.1
and the six steps of its proof (l.3942–4105), and Theorem 1.4 through Theorem 8.1 and
Propositions 8.2 and 9.1 (l.5079–5088). They differ from them at the places below, none of which
changes a statement. No result enters a proof as an axiom or as a hypothesis, apart from the
hypothesis of deviation 2 and that of the conditional form of deviation 10: every result the
proofs use is proved in Lean.

1. **Section 1.1, l.233–237: positivity of u.** The paper cites the Krein–Rutman theorem, the
   strong maximum principle and elliptic regularity. The Lean proof shows that every normalized
   smooth periodic solution is positive at every point, in three steps. Kato's bound: the operator
   of `eq:stationary-approx`, which is in divergence form, applied to √(u² + δ²) and integrated
   over the torus gives ∫ δ|∇u|²/(u² + δ²)^{3/2} ≤ ‖∇·F‖\_∞/ε for every δ > 0. A nodal lemma: a
   C¹ periodic function for which these integrals are bounded has ∇u = 0 at each of its zeros. The
   Hopf boundary-point lemma at a zero, proved with the barrier of Gilbarg and Trudinger, Lemma 3.4.
   If u > 0 at a point p and u vanishes somewhere, then the largest ball around p on which u stays
   positive has a zero of u on its boundary, where the nodal lemma gives ∇u = 0 and the Hopf lemma
   ∇u ≠ 0. So a solution that is positive at one point has no zero and is positive everywhere, and
   mass one gives such a point. See
   [`exists_integral_kato_le`](../StationaryKFP/Macroscopic/KatoBound.lean),
   [`gradient_eq_zero_of_integral_kato_le`](../StationaryKFP/Torus/NodalLemma.lean),
   [`inner_gradient_sub_neg_of_pos_on_ball`](../StationaryKFP/Calculus/HopfLemma.lean),
   [`pos_of_stationaryCorrectedOperator_eq_zero`, `IsCorrectedStationaryDensity.pos`](../StationaryKFP/Macroscopic/Positivity.lean).

2. **Section 1.1, l.232–237: existence and smoothness of u.** Existence is proved by a Galerkin
   method in Fourier coefficients. On each box of frequencies the truncated linear system has one
   more unknown than nontrivial equations, since the equation of the zero frequency vanishes, so it
   has a nonzero solution; bounds uniform in the box and a compactness argument give a nonzero,
   rapidly decaying solution of the full system. Its Fourier series is smooth because the
   coefficients decay rapidly, and it solves the equation. Its real or imaginary part is a nonzero
   real solution v; dividing v by v(p) at a point p where v(p) ≠ 0 gives a solution that is
   positive at p, hence everywhere by item 1, and dividing by its integral normalizes it. No weak
   solution is regularized. See
   [`exists_galerkin_solution`](../StationaryKFP/Macroscopic/GalerkinLimit.lean),
   [`contDiff_torusFourierSeries`](../StationaryKFP/Torus/FourierSeries.lean),
   [`exists_isCorrectedStationaryDensity_of_ne_zero`, `exists_isCorrectedStationaryDensity`](../StationaryKFP/Macroscopic/StationaryExistence.lean).

3. **Section 1.1, l.232: uniqueness of u.** Two normalized smooth solutions u₁ and u₂ coincide:
   u₁ > 0 by item 1, and for θ = u₂/u₁ the smooth case of the identity
   `eq:Leps-dirichlet-identity` of the paper (l.2040–2046) gives ε∫u₁|∇θ|² = 0, so θ is constant,
   and equal masses make it 1. This needs neither the resolvent estimate nor the bounds of
   Theorem 4.1. The uniqueness among H¹ solutions claimed in Lemma 4.2 (l.1998–1999) is also
   proved, but no main statement uses it. See
   [`eq_of_isCorrectedStationaryDensity_of_pos`, `integral_mul_stationaryCorrectedOperator_mul`](../StationaryKFP/Macroscopic/WeightedDirichlet.lean),
   [`IsCorrectedStationaryDensity.unique`](../StationaryKFP/Macroscopic/Positivity.lean).

4. **Sections 4–9: the solution u_ε.** The paper uses "the" solution u_ε of Section 1.1 with its
   smoothness and positivity (for example l.1661–1663 and l.2084–2086). Every Lean result about
   u_ε is proved for an arbitrary u in the class `IsCorrectedStationaryDensity b ε u`, where
   smoothness and periodicity are part of the class and positivity is item 1; for example, the
   bounds of Theorem 4.1 hold for every such u. No proof of Theorems 1.1–1.4 uses the uniqueness
   of u. The existence theorem of item 2 enters only where a proof needs some solution, for
   example as the weight of Lemma 4.2 or as the sequence u_{ε_j} of the first step of the proof of
   Theorem 1.3. See
   [`exists_stationary_bounds`](../StationaryKFP/Macroscopic/StationaryBounds.lean),
   [`IsCorrectedStationaryDensity.exists_pos_le_and_le`](../StationaryKFP/Macroscopic/FixedEpsRegularity.lean).

5. **Lemma 3.7 for φ^ε_∞ and Appendix A.** Wherever the proofs use Lemma 3.7 for φ^ε_∞, which is
   in the pair hypotheses of Section 5 for the actual error (l.2109–2111, l.3557–3561), they use
   the hypothesis of deviation 2 instead. So the proofs of Theorems 1.1, 1.2 and 1.4 use neither
   Appendix A, nor the results of Hairer and Pavliotis, nor the uniqueness of ρ. Of Appendix A
   the change of variables is proved for any drift: the generator identity of l.5399–5414, the
   preservation of mass by the rescaling of l.5415–5423, and its form for the forward equation
   (l.5424–5426), for the formal adjoint as the hypothesis of the conditional form of deviation 10
   writes it. The rest of its argument for the existence of ρ and for Lemma 3.7 for φ^ε_∞
   (l.5427–5482, without the uniqueness claim of l.5430) is proved under the hypothesis of the
   conditional form of deviation 10, as the library proofs of that form's two statements. No main
   statement uses any of them. See
   [`stationary_pair_hypotheses`](../StationaryKFP/Approximation/ActualPair.lean),
   [`hpGenerator_rescale`, `integral_hpRescale`](../StationaryKFP/Kinetic/HPRescaling.lean),
   [`stationaryKFPOperator_hpRescale`](../StationaryKFP/Kinetic/HPForward.lean),
   [`hpDensity_iff_exists_gaussianWeighted`](../StationaryKFP/Kinetic/HPCorrespondence.lean),
   [`memSM_centeredProfile_of_exp_mul_bounded`](../StationaryKFP/Kinetic/CenteredProfileSM.lean),
   [`exists_isKineticStationaryDensity_memSM_of_hpDensity`](../StationaryKFP/Kinetic/HPConditional.lean).

6. **Theorem 1.1, constant flows, l.3738–3741.** The printed proof identifies u_ε ≡ 1 and
   ρ^ε_∞ = M_b through the uniqueness of the normalized solutions. The Lean proof uses energy
   identities, for every ε > 0 and every ρ and u in the classes of deviation 1: on the torus
   ε∫|∇u|² = 0, so u ≡ 1; for constant b the energy identity ‖∇\_y φ‖²_𝓗 = −ε⟨𝒯φ, φ⟩\_𝓗 = 0 for
   the centered profile φ forces ∇\_y φ = 0, and the equation then forces φ to be constant, so ρ
   is a multiple of M_b, and the mass gives ρ = M_b. See
   [`eq_one_of_isCorrectedStationaryDensity_of_const`](../StationaryKFP/Macroscopic/ConstantFlowUniqueness.lean),
   [`eq_localMaxwellian_of_isKineticStationaryDensity_of_const`, `constant_flow_clause`](../StationaryKFP/Kinetic/ConstantFlowUniqueness.lean).

7. **Section 4 and l.2068–2069: the H¹ calculus.** Printed:
   `These integrations by parts are valid for $w\in H^1$ by approximation, since $w^2\in W^{1,1}$ and $b,c$ are smooth.`
   Each inequality and identity of Section 4 is proved first for C¹ or smooth periodic functions:
   the Sobolev embedding `eq:sobolev-chi`, the Poincaré and weighted Poincaré inequalities,
   `eq:anchored-poincare`, `eq:Leps-dirichlet-identity` and the steps of Lemma 4.2. These forms
   suffice for Theorems 1.1 and 1.2. One density lemma then gives the H¹ forms: every H¹ function
   is the H¹ limit of smooth periodic functions with the same mean, namely the real parts of the box
   truncations of its Fourier series, by Parseval's identity on the cell and the Fourier
   coefficients of a weak gradient. Each H¹ form is the limit of its smooth form, with the same
   constant, and the H¹ product rule behind l.2068–2069 is proved the same way. Theorem 1.4 uses
   the estimate `eq:limit-H1-resolvent` of Lemma 4.2 in its H¹ form, and Theorem 1.3 uses the
   density lemma inside the chain rule (item 9). See
   [`IsPeriodicH1With.exists_tendsto_h1Norm_sub`](../StationaryKFP/Torus/H1Density.lean),
   [`hasSum_sq_norm_torusFourierCoeff`](../StationaryKFP/Torus/FourierParseval.lean),
   [`IsPeriodicH1With.hasWeakGradient_mul`](../StationaryKFP/Torus/H1ProductRule.lean),
   [`exists_h1Norm_le_mul_hMinusOneNorm_h1`](../StationaryKFP/Macroscopic/ResolventEstimateH1.lean).

8. **Theorem 1.3, first step of the proof, l.3958–3968: compactness.** Rellich's theorem, which
   the paper uses without proof, is proved on the torus by Fourier tails: the box truncations S_N
   of the Fourier series satisfy ∫|w − S_N w|² ≤ ∫|∇w|²/(4π²(N + 1)²), and with weak compactness
   this gives a subsequence that converges weakly in H¹ and strongly in L² to the same H¹
   function. Weak compactness in H¹ is proved by the sequential Banach–Alaoglu theorem in L²,
   componentwise, and the almost everywhere convergent subsequence of l.3967 comes from
   convergence in measure. See
   [`IsPeriodicH1With.integral_norm_sub_sum_box_sq_le`, `exists_strictMono_isPeriodicH1With_strongLimit`](../StationaryKFP/Torus/Rellich.lean),
   [`exists_strictMono_isPeriodicH1With_weakLimit`](../StationaryKFP/Torus/WeakCompactness.lean),
   [`exists_strictMono_ae_tendsto_of_torusL2Norm`](../StationaryKFP/Torus/AESubsequence.lean).

9. **Lemma 7.1, l.3852–3898, and Theorem 1.3, l.4063–4072: the Sobolev chain rule.** Printed:
   `By the Sobolev chain rule for the Lipschitz function $T_{k\Lambda}$, we have $\tilde u\in H^1\cap L^\infty$.`
   Lemma 7.1 is proved as written, with the truncations T_k. The chain rule is proved only in the
   forms that the proofs use: C¹ outer functions with bounded derivative, the reciprocal on
   [a, ∞), the positive part, the vanishing of the gradient almost everywhere on a level set, the
   truncations T_k, and the product of two bounded H¹ functions, which gives u₀² ∈ H¹ with
   ∇(u₀²) = 2u₀∇u₀ (l.4065–4066). The chain rule for a general Lipschitz function is not stated. See
   [`IsPeriodicH1With.comp_contDiff`, `IsPeriodicH1With.inv_of_le`, `IsPeriodicH1With.mul_of_bounded`](../StationaryKFP/Torus/H1ChainRule.lean),
   [`IsPeriodicH1With.posPart`, `IsPeriodicH1With.ae_grad_eq_zero_of_eq`, `IsPeriodicH1With.truncate`](../StationaryKFP/Torus/H1Truncation.lean).

10. **Lemma 7.1, l.3929–3930: zero gradient.** Printed:
    `Since the torus is connected, the Poincar\'e inequality implies that $T_k(\theta)$ is constant.`
    An H¹ function whose weak gradient vanishes is almost everywhere constant; this is proved by
    mollification, without a Poincaré inequality: its convolutions with smooth bumps have zero
    derivative, and they converge to it almost everywhere. See
    [`IsPeriodicH1With.exists_ae_eq_const`](../StationaryKFP/Torus/ZeroWeakGradient.lean).

11. **Standard results used without proof.** Each is proved by its own route: the Gaussian
    Poincaré inequality `eq:gaussian-poincare` (l.2205–2212), with constant 1 for C¹ functions g
    with g, ∇g ∈ L²(M dy), by the rotation argument with two independent Gaussian variables (the
    proofs use its variance form); the Sobolev embedding `eq:sobolev-chi` (l.1682–1700), with the
    exponent μ of the paper, from the Gagliardo–Nirenberg–Sobolev inequality of Mathlib after a
    cutoff; the Poincaré–Wirtinger inequality (l.1891–1892) with the constant n2ⁿ, by an
    elementary argument, and the weighted form of l.2022–2023 from it; and the identity
    ‖D²u‖\_{L²} = ‖Δu‖\_{L²} (l.3061) and the "Fourier equivalence" of l.3232–3239 as exact
    identities for the Frobenius norms, by integration by parts. The Gaussian moments and Gaussian
    integration by parts are proved directly. See
    [`gaussian_poincare`, `integral_sq_sub_sq_integral_le`](../StationaryKFP/Gaussian/Poincare.lean),
    [`exists_eLpNorm_sq_le_sobolev`](../StationaryKFP/Torus/SobolevEmbedding.lean),
    [`exists_integral_sq_sub_integral_le`](../StationaryKFP/Torus/Poincare.lean),
    [`integral_sum_sq_second_partials_eq_integral_sq_laplacian`, `integral_sum_sq_third_partials_eq_sum_integral_sq_laplacian`](../StationaryKFP/Torus/HessianIdentity.lean).

12. **Theorem 1.4 without Theorem 1.3.** Printed (l.4838–4839):
    `On the right, $u_{\eps_j}\to u_0$ strongly in $H^1$, so both integrals converge.`
    The proof of Theorem 1.4 follows the first, second, fourth and fifth steps of the proof of
    Theorem 8.1, the equivalence of Proposition 8.2 and the bounds of Proposition 9.1, but it
    discharges each citation of Theorem 1.3 on this path by the hypothesis on u₀ or by the rate
    hypothesis: b·∇u₀ = 0 (l.4727–4732) and u₀ ∈ L² come from u₀ ∈ 𝓘_b, the mass one of u₀ from
    the hypothesis, and the strong H¹ convergence at l.4838–4839 from the assumed O(ε) rate. Of
    `IsSelectedLimit`, only u₀ ∈ 𝓘_b and the mass are used. As in the paper, the sharpness comes
    from the lower bound of Proposition 9.1. Theorem 1.3 is proved separately, and the
    parts of Theorem 8.1 and Propositions 8.2 and 9.1 whose printed arguments use its convergence
    (𝔎_b(ε) → 0, the lower bound of Proposition 8.2, and the convergence in Proposition 9.1) are
    proved from it. See
    [`exists_isTransportCorrector_of_h1Norm_sub_le`](../StationaryKFP/Macroscopic/LimitCorrectorRate.lean),
    [`IsSelectedLimit.exists_tendsto_competitor`, `IsSelectedLimit.exists_mul_le_torusL2Norm_sub`](../StationaryKFP/Macroscopic/SelectedLimitRate.lean),
    [`IsSelectedLimit.tendsto_weightedL2Norm_sub_localMaxwellian_mul`](../StationaryKFP/Approximation/KineticConvergence.lean).

13. **Local replacements.** The null case of Lemma 3.3 (`lem:corrector-coercivity`,
    l.1492–1513), S ≡ 0 ⇒ b constant, is proved by integrating the Killing relation along rays,
    with one derivative of b, instead of differentiating it. `eq:T` is derived from
    `eq:T-decomposition`, the reverse of the printed order (l.1142–1153). The zero mass of the
    error h^ε (l.1583–1584) is proved by the change of variables (x, v) ↦ (x, v − b(x)) with unit
    Jacobian of l.1095. The bound ‖∇·𝒟_ε‖\_{H⁻¹} ≤ ‖𝒟_ε‖\_{L²} of l.2347 is replaced by Lemma 4.2 in
    divergence form with the Cauchy–Schwarz inequality. In Steps 1–4 of the proof of Theorem 4.1,
    which test the equation against functions Φ'(u), the whole flux ∇u + cu is integrated by parts
    at once, so Step 1 does not use the identity ∫∇·c dx = 0 of l.1715–1719. The uniqueness step
    of Lemma 4.2 (l.2080–2088) needs no separate case ε > 1, since `eq:limit-H1-resolvent` holds
    with one constant for every ε > 0. See
    [`strainRate_eq_zero_iff`](../StationaryKFP/Approximation/StrainNull.lean),
    [`transportOperator_eq`](../StationaryKFP/Approximation/TransportIdentities.lean),
    [`integral_centeredProfile_sub_firstOrderProfile_eq_zero`](../StationaryKFP/Approximation/ErrorMass.lean),
    [`exists_resolvent_estimate_of_eq_neg_divergence`](../StationaryKFP/Macroscopic/ResolventEstimate.lean),
    [`IsCorrectedStationaryDensity.integral_deriv_mul_diffusionOperator_eq_zero`](../StationaryKFP/Macroscopic/TestedEquation.lean),
    [`ae_eq_of_weakTransport_eq_mul_weakDiffusion`](../StationaryKFP/Macroscopic/ResolventEstimateH1.lean).

14. **Steps where the Lean proofs add detail.** Each holds as the paper uses it, and the Lean proofs
    supply an argument:
    - l.2135–2136, `Since $h,R\in\cS_M$, all integrations by parts, $x$-differentiations, and polynomial velocity moment pairings below are classical.`:
      a fiber-domination lemma bounds every derivative of a function in 𝒮_M by a function of y
      with finite Gaussian moments of all orders;
    - l.2022–2028: the weighted Poincaré inequality for the probability measure u_ε dx, and from
      it `eq:q-weighted-poincare`;
    - l.2039–2046 and l.2068–2069: the integrations by parts in the proof of Lemma 4.2, for
      θ ∈ H¹ in `eq:Leps-dirichlet-identity` and for w ∈ H¹ in Step 2, by the density lemma of
      item 7, without the H¹ product rule;
    - l.2345–2348: Lemma 4.2 applies to q = Πh because the mean of q is ∫hM dx dy = 0 by the mass
      condition, so q lies in V;
    - l.3857–3858: the gradient vanishes almost everywhere on a level set (item 9);
    - l.3959–3966: the strong L² limit is the weak H¹ limit (item 8);
    - l.4022–4023: Λ = max{C_b, 1/c_b} ≥ 1, from the mass one of w on a cell of volume one;
    - l.4098: ∇u₀ = 0 from u₀ = 1, by the uniqueness of weak gradients;
    - l.4929–4930: b ≡ 0 ⇒ u₀ = 1, through the uniformity criterion.

    See [`MemSM.exists_iteratedFDeriv_le`](../StationaryKFP/Kinetic/FiberDomination.lean),
    [`exists_integral_sq_mul_le_weighted_h1`](../StationaryKFP/Torus/PoincareH1.lean),
    [`exists_resolvent_weighted_poincare_h1`](../StationaryKFP/Macroscopic/ResolventEstimateH1.lean),
    [`weakTransport_sub_mul_weakDiffusion_mul_self_eq`](../StationaryKFP/Macroscopic/WeightedDirichletH1.lean),
    [`integral_maxwellianProjection`](../StationaryKFP/Kinetic/SMBridges.lean),
    [`IsSelectedLimit.ae_eq_of_ae_le_of_le`](../StationaryKFP/Macroscopic/SelectedLimit.lean),
    [`HasWeakGradient.ae_eq`](../StationaryKFP/Torus/H1Basics.lean),
    [`IsSelectedLimit.exists_mul_le_torusL2Norm_sub`](../StationaryKFP/Macroscopic/SelectedLimitRate.lean).

## What is outside the scope

- **Results without a Lean statement.** Remark 3.2 (`rem:gaussian-profile`), Remark 3.4
  (`rem:role-of-strain`), Propositions 6.7 and 6.8 (`prop:microscopic-correction`,
  `prop:second-moment`), Propositions 7.2–7.4 and Corollary 7.5 (`prop:nonuniform-witness`,
  `prop:planar-elliptic-nonuniformity`, `prop:elliptic-depletion`, `cor:intro-elliptic`), and
  Remark 9.2 (`rem:microscopic-limit`). No proof of Theorems 1.1–1.4 uses them. Every other
  numbered result on the proof paths of the main theorems is proved as a library theorem:
  Lemmas 3.1 and 3.3, Proposition 3.5, Lemma 3.7 for h^ε and R^ε_u, Theorem 4.1, Lemma 4.2,
  Proposition 5.1, Lemmas 5.2–5.5, 6.1–6.4 and 6.6, Proposition 6.5, Lemma 7.1, Theorem 8.1 (in
  the form of deviation 21), and Propositions 8.2 and 9.1; Definition 3.6 is the definition
  `MemSM`.
- **Material without Lean counterparts.** Section 2 (`sec:formal-ideas`, l.728–1046), apart from
  the space 𝓗 = L²(M dx dy) that it defines at l.988, which is `gaussianPhaseMeasure`; the
  motivation, figures, related work and outline of Section 1; the identities of
  `eq:strain-rotation` beyond the definition κ_b = ∇·c; Section 7.2 (`sec:uniformity-cases`);
  Section 7.5 (`sec:wolansky`); the discussion of correctors and of fractional rates in
  Section 8.2, l.4852–4891; the discussions after Propositions 8.2 and 9.1; and Section 10
  (`sec:examples`). Of Section 10 the Lean files check two cases. For constant b, ρ = M_b and
  u ≡ 1 satisfy every hypothesis of the main theorems at every ε, and u₀ = 1. For the shear flow
  b(x) = (sin 2πx₂, 0, …, 0), the case U = sin 2π· of l.5181–5182, u ≡ 1 at every ε > 0, u₀ = 1,
  and χ = 0 solves the corrector equation; the kinetic claims of Section 10.1 are not checked. See
  [`constant_flow_witness`](../StationaryKFP/Examples/ConstantFlow.lean),
  [`isSelectedLimit_const`](../StationaryKFP/Examples/DefinitionChecks.lean),
  [`shear_macroscopic_witness`](../StationaryKFP/Examples/ShearFlow.lean).
- **The kinetic density.** The uniqueness of the normalized solution of `eq:stationary-kfp` (l.232,
  l.238–241, l.5427–5430) and its sign are not formalized for non-constant b; for constant b, every
  normalized ρ whose centered profile lies in 𝒮_M equals M_b (entry 4). The existence of the
  solution for every admissible b, and the derivation in Appendix A of its smoothness and of Lemma
  3.7 for φ^ε_∞ from the results of Hairer and Pavliotis (l.5373–5378, l.5424–5482), are stated in
  Lean only as the conditional form of deviation 10, with the conclusion of their Theorem 3.1 as a
  hypothesis (deviations 2 and 10); the two statements of that form are proved (item 5 of the proof
  routes), and no statement of the formalization is unproved. For non-constant b, Lean proves,
  through the conditional form, that the class of ρ in Theorems 1.1, 1.2 and 1.4 is nonempty if the
  conclusion of Hairer and Pavliotis's Theorem 3.1 holds for that b, and does not prove that
  conclusion; an explicit ρ is exhibited for constant b only, and for the shear flow only the
  hypotheses on u and u₀ are exhibited.
- **The corrected density.** The main statements concern smooth solutions of
  `eq:stationary-approx`. Uniqueness among H¹ solutions is a library theorem (deviation 8); the
  regularity of weak solutions is not formalized.
- **The Sobolev chain rule** for a general Lipschitz function is not formalized; the proofs use
  only the forms listed in item 9 of the proof routes, which are proved.
- **Cited results.** No axiom is added, and every result the proofs use is proved in Lean. Of the
  results the paper cites, the Krein–Rutman theorem, the strong maximum principle and elliptic
  regularity are avoided (items 1–3 of the proof routes). The results of Hairer and Pavliotis are
  not used: the conditional form of deviation 10 states the conclusion of their Theorem 3.1 as a
  hypothesis.
- **Documentation comments.** The documentation comments in the six files of the main
  statements, and in the two files of the conditional form of deviation 10, were written before
  the proofs, and some are out of date: they describe the proofs as placeholders and say that no
  other module may import them until their proofs are in place; the summaries of
  `weighted_L2_approximation`, `projection_structure` and
  `rate_iff_transport_corrector` describe the paper's ρ^ε_∞ and do not mention the hypothesis on
  the centered profile; the summaries of the two statements about u name the Krein–Rutman
  argument of the paper, which the Lean proofs do not use (items 1–3 of the proof routes); and the
  comments of `exists_isKineticStationaryDensity_of_hpDensity`, written while the withdrawn
  existence statement of deviation 10 stood, still name that statement
  (`exists_isKineticStationaryDensity`) as if it remained. The Lean statements, as described in
  this record, take precedence.

## Sources used only as references

- **Hairer and Pavliotis (2004)**, cited as `HairerPavliotisPeriodicHomogenization2004` (l.240,
  l.584, l.5374, l.5378, l.5427, l.5433). The conclusion of their Theorem 3.1 (J. Stat. Phys. 117
  (2004), p. 267) is stated in Lean only as the hypothesis of the conditional form of deviation
  10 and of the library theorems that prove that form (item 5 of the proof routes); it is proved
  in Lean only for a constant drift, and no other statement or proof assumes it. Otherwise the
  Lean files take only the generator L_HP as Appendix A prints it (l.5377–5391), and its formal
  adjoint as that hypothesis writes it, to check the change of variables of Appendix A. The
  hypothesis was checked against the journal version; no version of their paper is pinned. See
  [`hpGenerator`, `hpGenerator_rescale`](../StationaryKFP/Kinetic/HPRescaling.lean),
  [`stationaryKFPOperator_hpRescale`](../StationaryKFP/Kinetic/HPForward.lean),
  [`exists_hpDensity_const`](../StationaryKFP/Examples/HPConstantFlow.lean).
- **Bakry, Gentil and Ledoux, *Analysis and Geometry of Markov Diffusion Operators* (2014)**,
  cited as `BakryGentilLedouxAnalysisGeometry2014` (l.2206): only the statement of the Gaussian
  Poincaré inequality with constant 1 is taken from it, and the Lean proof (item 11 of the proof
  routes) does not depend on the book. No edition is pinned.
- **Gilbarg and Trudinger, Lemma 3.4**, the Hopf boundary-point lemma, which the paper does not
  cite: the Lean proof of the Hopf lemma (item 1 of the proof routes) follows its barrier
  argument. No edition is pinned.
- The authors' earlier work (`MoriSintavanurukVanErrorAnalysis2025`) and the other works cited in
  Sections 1, 3, 7 and 10 contribute nothing to the formalization.
- **Lean libraries.** Lean and Mathlib `v4.35.0-rc2` (Mathlib commit
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`) with the dependencies of Mathlib; no other Lean code
  is used.
