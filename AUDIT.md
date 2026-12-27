# Verification of Newton-I

## Statement and scope

[RevisedStatement.lean](NewtonI/RevisedStatement.lean) defines two propositions using only [Specification.lean](NewtonI/Specification.lean) and Mathlib. [RevisedPaths.lean](NewtonI/RevisedPaths.lean) proves both in `NewtonI.Specification.Review`. Their assumptions about the initial density are internal to the universally quantified statements. Neither proof takes a probability estimate as an external assumption.

| Result | Closed proof | Further checks |
| --- | --- | --- |
| [Theorem A](NewtonI/RevisedStatement.lean#L51) | [`theorem_A_revised`](NewtonI/RevisedPaths.lean#L76) | [Equivalence to the original statement](NewtonI/RevisedPaths.lean#L72), [path conclusion alone](NewtonI/RevisedPaths.lean#L80) |
| [Total variation proposition](NewtonI/RevisedStatement.lean#L87) | [`p_tv_revised`](NewtonI/RevisedPaths.lean#L115) | [Same exponent as the labelled estimate](NewtonI/RevisedPaths.lean#L94), [full set of law estimates](NewtonI/RevisedStatement.lean#L77) |

The reference and revised texts have the same 74 labelled theorem, proposition and lemma environments in the same order. In a local byte comparison, 72 were unchanged. The revised targets address the other two, `thm:main` and `p:tv`. The comparison concerns the statement environments. Kernel checking verifies the Lean statements and proofs. Neither check establishes a line-by-line correspondence with the surrounding prose.

| Input | Value |
| --- | --- |
| Revised manuscript SHA-256 | `53918bce1d2c1aa3f85e3a3ffc5a8f977588496da81456394a869489d56c2697` |
| Original manuscript SHA-256 | `909cd6e2d409ce5ff7fc4336ca41b2508e4e65cf22299804c56dd302c9a9483c` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc2` |
| Lean commit | `97c12b4b3a30da846df0acb6ea9bedffa21428ea` |
| Mathlib commit | `9f5e3ee2890d150b4b0cd169c90365256c03287b` |
| Source and configuration digest | `e06e42bdb2c3eb9d00165f6b72badae7d338c1e9bdcbaebbcc4cca8abc7d6bef` |

[The input list](audit/inputs.sha256) has SHA-256 `f68a12ab2a1e0808ffdcf47e96833e9bfee9f0abbbd3e295c3391691c4a03c69`. It covers the 3,300 local library modules, the three build configuration files and the verification code. To compute the source and configuration digest, use the input lines for the library modules and build configuration files, sorted by relative path. Each line contains the lowercase SHA-256 value, two spaces, the path and a newline. The digest is SHA-256 of those UTF-8 bytes. The verification code is hashed separately in the same list, so it can evolve without changing this identifier for the proof.

| Library | Modules | Role |
| --- | ---: | --- |
| NewtonI | 1,721 | Attractive dynamics, proof, independent statement and example |
| CoulombR3 | 1,568 | Shared estimates, geometric and graph arguments and integration machinery |
| ColdMeanField | 11 | Transitive support libraries |

All local modules are reachable from `NewtonI`. The 1,579 local dependencies outside the NewtonI tree are already required by `NewtonI.Independent`. The CoulombR3 sources were checked byte for byte against their original release copy.

## Mathematical checks

* **Fixed labels.** [FixedLimits](NewtonI/RevisedStatement.lean#L24) uses `n : Set.Ici k` for both limits, with k fixed and positive. The first identity gives the product law for the labelled characteristics under the original coupling. The two directions of [fixedLabels_iff](NewtonI/RevisedPaths.lean#L47) restrict to these counts and recover the full limits of any extension. [FixedLabels](NewtonI/RevisedStatement.lean#L38) asserts path total variation one at every n ≥ max(2,k). [TVConclusion](NewtonI/RevisedStatement.lean#L77) states the equivalent finite range 2 ≤ n and 1 ≤ k ≤ n independently of the uniform threshold for one-time estimates.
* **Tail event.** [maxPeak_eq](NewtonI/RevisedPaths.lean#L67) identifies the maximum on survival with the previous disjunction. The proof of [statement_iff](NewtonI/RevisedPaths.lean#L72) changes only these events and the fixed-label clause. It keeps the threshold, the symmetric Borel event, the rate constants and the order of the quantifiers.
* **Physical dynamics.** The vector field uses the negative inverse-square force and sums over labels other than the receiving label. The time horizon is the supremum over regular motions with distinct positions. The separately defined observing maps agree with every regular solution before failure. The proof includes measurability, lifetime zero at an initial coincidence, and continuation past the observation time on the good event.
* **Initial and continuum laws.** The sample is a finite product of Lebesgue densities. The limiting density is smooth on the time strip, has unit mass, solves the transport equation with the attractive field, and is the law transported by the stated characteristics. The density is chosen before the observation time. [FiniteObservables](NewtonI/Specification.lean#L102) gives a common bound on the support, probability normalization for every sample size and time, integrability of the velocity marginal at each spatial point, and integrability of both continuum energy expressions. The comparison uses the Euclidean norm for the gradient bound in the explicit time window.
* **Joint event.** One particle threshold and one triple of constants apply to the permutation-invariant event, every label count and every tail level. In the label error each label has its own time supremum. For Wasserstein distance the infimum includes all couplings, and the bound includes finiteness of the infimum. Euclidean phase distance induces the uniform metric on continuous paths. The potential error compares positive magnitudes.
* **Failure and laws.** Failure by the observation time sends every observed label to an isolated point. It also contributes to the error probability for path convergence. Total variation uses a supremum over measurable sets. The weak limits use all bounded continuous test functions. The failure and surviving extreme events are disjoint and Borel.
* **Concrete example.** [Warm.full_window](NewtonI/Warm.lean) applies the theorem to a single smooth triaxial density at the full explicit time. The normalized radial profile, polynomial shift, distinct spatial variances, conditional moments and symmetry obstruction are checked [in Lean](NewtonI/Warm/). Its joint event is nonempty and has probability tending to one in the stated sense.

## Kernel and dependency checks

The verification uses [CheckStatement.lean](audit/CheckStatement.lean), [Axioms.lean](audit/Axioms.lean) and [Replay.lean](audit/Replay.lean). The first checks 140 named theorems with their axiom reports and the principal mathematical definitions. The second visits constants by **owning module** so that private and generated declarations are included. The original target depends on 57 local declarations belonging to the original statement module. The revised targets depend on 62 and 43 local declarations, respectively, all in the two statement modules. Neither revised target depends on the original sequences padded below the valid label range.

| Root | Local declarations in its dependency graph | Local modules in that graph | Skipped dependencies |
| --- | ---: | ---: | ---: |
| `NewtonI.theorem_A` | 27,460 | 2,418 | 0 |
| `NewtonI.independent_physical_phases` | 27,686 | 2,430 | 0 |
| `NewtonI.Specification.verified` | 27,787 | 2,432 | 0 |
| `NewtonI.Specification.Review.theorem_A_revised` | 27,809 | 2,434 | 0 |
| `NewtonI.Specification.Review.p_tv_revised` | 27,131 | 2,374 | 0 |

The actual dependency graph includes `Run.success_iid`, the two exterior estimates on the original labels, the three diagonal branches, the pin moment estimate, the aggregate bound, the two cycle integrals, `Rates.p_rates`, `Rates.limits_and_tv` and `Extreme.p_extreme`. The audit enforces 45 such dependencies in each of the four formulations of Theorem A. The separate proof of total variation goes through `Rates.label_rate`, `Initial.proposition_tv`, `Statement.fixed` and `Review.recover`. The audit checks these links and excludes a dependency on `NewtonI.theorem_A` in that proof.

[DependencyPaths.lean](audit/DependencyPaths.lean) searches both declaration types and bodies from each revised root. Of 140 named checkpoints, 97 are reachable from the revised Theorem A and 81 from the revised total variation proposition. In total 99 occur in one or both graphs and 41 are separately checked. Each line of `verification/<run>/paths.log` marked `ROUTE` gives one shortest chain of direct references from the indicated root. `OTHER` records no path from that root. For instance, the main proof uses the individual exterior and diagonal branches and the book selection bound. The three combined statements `p_outside_closed`, `p_diag_uniform_closed` and `l_goodtimes_list` are available separately.

* There are **48,695 distinct local declarations**, including **36,052 theorems**. All 140 named axiom queries return exactly `propext`, `Classical.choice` and `Quot.sound`. There are no local axiom declarations.
* The replay starts with Mathlib and reads the local compiled modules as data. The first pass verifies **48,648 safe declarations**, including every theorem, with the execution helpers absent. A second pass checks **47 compiler-generated definitions**, consisting of 42 partial `_unsafe_rec` definitions and 5 unsafe `ctorIdx._impl` definitions. They retain their original safety flags and are checked both separately and together. None occurs in a main proof graph. The final kernel environment is checked against every distinct local declaration, including bodies, binder annotations and regenerated recursor rules.
* **Controls.** For each of the 47 companions, the verification requires kernel rejection of an ill-formed type, a wrong body, and a safe alias referring to the companion. It also checks acceptance of the safe alias using the parent definition. For the 42 recursive companions, it tests rejection when the recursive block is removed. These checks concern declaration typing and the safety boundary. No termination claim is made for generated execution code.
* Across separate import branches, the reader finds 95 identical copies and one additional proof of the same theorem, `CoulombR3.Section2.eventually_const_mul_rpow_le`, in [Paths](CoulombR3/Section2/Paths.lean#L218) and [Remainder](CoulombR3/Section2/Remainder.lean#L32). The second proof is also checked under a fresh in-memory name.
* Starting at the safe declarations and the extra proof, the traversal of **121,427** distinct constants includes referenced Mathlib and Lean declarations. It finds only the same three axioms. This traversal reads actual constants independently of the stored axiom summaries.

The dependency source includes two ordinary proved lemmas named `admit` in [SpeedCover](CoulombR3/Section3/SpeedCover.lean#L70) and [SpreadAdmit](CoulombR3/Section3/SpreadAdmit.lean#L55). Their uses are applications of those declarations. The kernel and axiom checks also cover these files.

## Build and reproducibility

On 27 December 2026, `lake build NewtonI` passed in the original project. A second build of the standalone package passed with the locked dependencies. The two revised modules and the root were compiled in both projects. The unchanged modules reused build artifacts from the [previously checked source builds](https://github.com/d3c9dent/newton-i-lean/blob/ce26dfed1d1a19464a0272985292a43aaef188f5/AUDIT.md#build-and-reproducibility). The current run performed a full kernel replay over Mathlib.

The standalone command `python3 scripts/verify.py --skip-cache` checked all 3,309 input hashes before and after verification. It started with 3,298 local artifacts from the previous version. Lake compiled both new modules and rebuilt the root. It validated the 9 pinned dependency revisions and 11 search directories. The original and standalone environments gave byte-identical statement, axiom and dependency path logs. The table gives the standalone verification log digests.

| Log | SHA-256 |
| --- | --- |
| `axioms.log` | `6f5431c06fca176d896805b0054600949ffb9cffc137087a09da995f04d11812` |
| `paths.log` | `eb3742b2ac440fc74829190705cc8f9bc0221a447780b5961556bf6ffd80547a` |
| `replay.log` | `a41f8993e3598048af281d04dfe307f1f1bdba52805387979f931701491e87b2` |
| `statement.log` | `6cc3a6cab54aadf27b02963551f878a5bc11a331f46e6dc47035fae981f0dd29` |

In a separate local test, 27 positive and negative cases checked the validator. They included a changed source, an unreferenced module, a statement importing proof code, missing axiom checks, an omitted proof, a removed equivalence and a disconnected labelled rate.

For a new checkout use `python3 scripts/verify.py --fresh --compact`. [The verification instructions](README.md#verify) also cover the optional exports of named proofs and of all safe local declarations. The checks of the earlier snapshot are preserved in [its audit report](https://github.com/d3c9dent/newton-i-lean/blob/ce26dfed1d1a19464a0272985292a43aaef188f5/AUDIT.md#exported-proof-checks).

## Independent rebuild and proof export

A new directory containing the [revised proof sources](https://github.com/d3c9dent/newton-i-lean/commit/5d5a99bb4d1bb8b1d2b5742185924e43eaf33107) started with **zero local build artifacts**. Only the nine locked external dependencies were cached. The command `python3 scripts/verify.py --skip-cache --compact` took 5,374.4 seconds, including verification. The build log contains a successful compilation for every one of the 3,300 local modules. The source list, the compiled modules and the set of local modules imported by Lean agree. The four logs in the table above and the dependency record were byte-identical to those from the incremental check. The build reported 1,628 warnings in existing modules. Neither revised module produced a warning.

The command `python3 scripts/export_check.py --all-local` then exported the safe declarations from a new kernel replay. All five programs accepted the same export. The programs were `leanchecker-paranoid`, `nanoda_bin`, `con-leche --verified`, `con-ron --verified` and `lean4lean --import`. The 47 generated execution helpers were checked separately in Lean as described above.

| Check | Result |
| --- | ---: |
| Local roots including the additional proof | 48,649 |
| Local theorem proof terms including the additional proof | 36,053 |
| Named theorems present with proofs | 140 of 140 |
| Theorem records including dependencies | 92,695 |
| Declarations including constructors and recursors | 122,339 |
| Export size in bytes | 1,602,443,281 |

The programs report different counts. `nanoda_bin` reports 122,339. Removing the 1,995 constructor and 1,842 recursor records gives 118,502, the number printed by both `con-leche` and `con-ron`. Subtracting the three axiom records gives 118,499, the number printed by `lean4lean`. The default Lean kernel reports acceptance without a count.

The SHA-256 of the exported proof data was `ae75671a8acd23190a4e8c7e04de4b128718c25a15d8516c86dc2c75d0be40c5`. A separate local check read 28,529,634 expression records directly from this export. It recovered the five proof graph sizes, the three statement graph sizes and the same three axioms. It also checked all 262 distinct edges in the reported dependency paths, verifying a shortest path for every reachable named result from each revised proof.

## Proof organization and adaptations

The formal proof uses the fixed parameters and terminal estimates at the places where they are consumed. The statements of the intermediate deterministic comparisons naturally include prefix hypotheses. The final statements discharge the associated probability estimates under the original initial law.

- **Sections 1–4.** The proof reuses the graph calculus, concentration tools and estimates independent of the sign of the force. The attractive binary comparison and estimates for high speeds are established for Newtonian histories. See [binary transfer](NewtonI/Transfer/Proposition.lean), [physical tests](NewtonI/Physical/Local.lean) and [rank selection](NewtonI/Selection/Extract.lean).
- **Section 5.** The exterior proof compares two histories with common initial data outside the measured vertices. The two histories keep their own markings, rank budgets and witnesses. The exterior rank increments coincide, and a common stopping rule reserves room for both. The position supersolution is $N^2$. The selected diagonal expansion uses the smaller base rank as reference and restricts the sums to common reachable grades. A joint edge inside the graph is paid once. See [the two certificates](NewtonI/Outside/Dual.lean), [the supersolution](NewtonI/Outside/Direct.lean) and [the common series](NewtonI/Diagonal/CommonSeries.lean).
- **Section 6.** The main proof chooses [an adjacent gap in the scales](NewtonI/Pins/Layer.lean#L99) for each witness graph and [builds the reduction](NewtonI/Pins/Plan.lean#L98). The [trace records](NewtonI/Pins/Ledger.lean#L57) include every forest edge of each relevant chord walk. The [moving set](NewtonI/Pins/PlanWindows.lean#L51) combines prescribed edges, internal marked edges and those forest edges. The [time estimates](NewtonI/Pins/ReadTime.lean#L30) impose the interquartile condition on the recorded weak edges in both the ordinary and replacement cases. The replacement time measure can have mass greater than one. The proof first resamples with an auxiliary law of equal mass and then compares to the full replacement product. The aggregate tail estimate enters the first-failure proof. See [the selection estimate used in Theorem A](NewtonI/Pins/PlanSelect.lean#L87), [the combined list formulation](NewtonI/Pins/PaperTimes.lean#L57), [deep measurements](NewtonI/Coordinates/Deep.lean) and [aggregate bounds](NewtonI/Descent/Paper.lean).
- **Sections 7 and 8.** A harmonic continuation inside an unused comparison core gives a globally defined auxiliary predictor. The estimates on the physical arc preserve the uncut force. The two-time argument uses the actual large-edge weight to split the ranges. For a fixed comparison distortion there is a [uniform kernel coefficient](NewtonI/Occupy/FixedPaper.lean) with the dyadic upper endpoint included. The integration proof also allows growing comparison costs. It uses the explicitly charged coefficient $W^{16}$ in [Duo](NewtonI/Duo/Funds.lean), where $W=b^{a}$ and $a$ is `Anchor.amount`. The [exponent budget](NewtonI/Anchor/Wallet.lean) pays for these powers in the choice of the small scale.
- **Section 9.** [The first-failure bound](NewtonI/Run/Success.lean) and [the label rate](NewtonI/Rates/Labels.lean) supply the hypotheses for the transport, energy and law estimates. [The final event](NewtonI/Conclusion/Event.lean) incorporates the extremes with a common exponent and common constants.

## Manuscript index

The 74 rows link to 100 named declarations and follow the labelled results in the source version identified above. Each link goes to a Lean declaration. Multiple declarations may split cases of a result. Some are general statements, some are specializations to the scales used in the proof, and some present the estimates in a different form. The index does not assert that every named wrapper is an ancestor of Theorem A or that the prose and formal derivations are identical. [CheckStatement](audit/CheckStatement.lean) checks the axioms of every declaration linked in the table.

### Main statement

| Label | Subject | Lean entry |
| --- | --- | --- |
| `thm:main` | Independent phases and fixed labels | [`theorem_A_revised`](NewtonI/RevisedPaths.lean#L76), [`independent_physical_phases`](NewtonI/Independent.lean#L81), [`theorem_A`](NewtonI/TheoremA.lean#L24) |

### §1. Field estimates and binary scale

| Label | Subject | Lean entry |
| --- | --- | --- |
| `p:classical` | Smooth solution, uniqueness and continuation | [`proposition_classical`](NewtonI/VP/TowerMixed.lean#L303) |
| `l:window` | Explicit field bounds on the full window | [`lemma_window`](NewtonI/VP/Window.lean#L47) |
| `l:binaryvolume` | Volume control for a binary comparison | [`lemma_binaryvolume`](NewtonI/Binary/Proposition.lean#L75) |
| `p:binarytransfer` | Signed transfer in an external field | [`proposition_binarytransfer`](NewtonI/Transfer/Proposition.lean#L80) |
| `l:binarytube` | Stable covering tubes | [`lemma_binarytube`](NewtonI/Cover/Proposition.lean#L104) |

### §2. Geometry up to a first failure

| Label | Subject | Lean entry |
| --- | --- | --- |
| `l:pulse` | Isolated passage estimates | [`lemma_pulse`](NewtonI/Passage/Lemma.lean#L40) |
| `p:local` | Local tests on the physical prefix | [`proposition_local`](NewtonI/Physical/Local.lean#L67) |
| `p:occupation` | Occupation away from the isolated regime | [`proposition_occupation`](NewtonI/Occupation/Proposition.lean#L32) |
| `l:weight` | Mass of a time measure | [`lemma_weight`](NewtonI/Occupation/Weight.lean#L49) |
| `l:secant` | Force differences for a pair of histories | [`lemma_secant`](NewtonI/Secant/Combine.lean#L67) |
| `l:mixedpulse` | Mixed first moments | [`lemma_mixedpulse`](NewtonI/Mixed/Width.lean#L54) |
| `l:repeat` | Repeated visits | [`lemma_repeat`](NewtonI/Repeat/Cases.lean#L71) |

### §3. Independent characteristics

| Label | Subject | Lean entry |
| --- | --- | --- |
| `l:poly` | Coarse, fine and pre-bulk path covers | [`lemma_poly_coarse`](NewtonI/Net/Joint.lean#L82), [`fine`](NewtonI/Net/Link.lean#L46), [`prebulk_fine`](NewtonI/Net/Restoration.lean#L57) |
| `p:test` | Sampling tests against the independent flow | [`proposition_test`](NewtonI/Probe/Proposition.lean#L60) |
| `p:bulk` | Improved bound for the primitive | [`proposition_bulk`](NewtonI/Bulk/Proposition.lean#L64) |
| `l:separation` | Two-time separation for the extended flow | [`two_time_lintegral_le`](NewtonI/Extended.lean#L134) |
| `l:two` | One test, a squared kernel, paired tests and the mixed estimate | [`lemma_2_2_Wone`](NewtonI/PathIntegrals.lean#L190), [`lemma_2_2_WB2`](NewtonI/PathIntegrals.lean#L231), [`lemma_2_2_WW`](NewtonI/PathIntegrals.lean#L530), [`lemma_2_2_mixed`](NewtonI/PathIntegrals.lean#L926) |
| `l:path` | Iterated integrals along paths | [`lemma_2_3_path`](NewtonI/PathIntegrals.lean#L1360), [`lemma_2_3_path_ge_three`](NewtonI/PathIntegrals.lean#L1409) |
| `p:fan` | Several paths sharing endpoints | [`proposition_fan`](NewtonI/Fan/Proposition.lean#L51) |

### §4. Graph selection

| Label | Subject | Lean entry |
| --- | --- | --- |
| `thm:rank` | Rank propagation on stamped graphs | [`theorem_B`](NewtonI/Graphs.lean#L21) |
| `thm:extract` | Extension and deletion | [`theorem_C`](NewtonI/Graphs.lean#L55) |
| `l:join` | Allocation under an edge-disjoint union | [`lemma_2_8_join`](CoulombR3/Section2/Terminal.lean#L638) |
| `l:tails` | Large graph tail | [`tails_eventually`](CoulombR3/Section2/TerminalPaper.lean#L99) |
| `p:terminal` | Terminal rank bound | [`proposition_terminal`](NewtonI/Selection/Terminal.lean#L42) |
| `p:selection` | Selection by graph extensions | [`proposition_selection`](NewtonI/Selection/Extract.lean#L21) |
| `l:span` | Time span on cycles | [`lemma_span`](NewtonI/Sync/Graph.lean#L47) |
| `l:lags` | Time lags on cycles | [`lemma_lags`](NewtonI/Sync/Lags.lean#L39) |
| `l:grow` | Growth step | [`lemma_grow`](NewtonI/Reduce/Grow.lean#L20) |
| `p:reduce` | Reduction to a forest with recorded cycles | [`proposition_reduce`](NewtonI/Reduce/Proposition.lean#L113) |

### §5. Exterior and diagonal response

| Label | Subject | Lean entry |
| --- | --- | --- |
| `l:dressed` | Response within a binary | [`lemma_dressed`](NewtonI/Dressed/Proposition.lean#L22) |
| `l:walkshape` | Shape of the support of a chronological word | [`lemma_walkshape`](NewtonI/Words/Shape.lean#L84) |
| `l:walkintegral` | Integration over that support | [`lemma_walkintegral`](NewtonI/Cycles/Integral.lean#L30) |
| `p:outside` | Exterior comparison and return integral | [`p_outside_closed`](NewtonI/Outside/Closed.lean#L62), [`p_outside_selected_real_labels`](NewtonI/Outside/Return.lean#L272), [`p_outside_deep_real_labels`](NewtonI/Outside/Return.lean#L349) |
| `p:diag` | Selected paths, joint response and deep points | [`p_diag_uniform_closed`](NewtonI/Diagonal/Paper.lean#L905), [`p_diag_selected_path`](NewtonI/Diagonal/Paper.lean#L333), [`p_diag_selected_joint`](NewtonI/Diagonal/Paper.lean#L375), [`p_diag_deep`](NewtonI/Diagonal/Paper.lean#L559) |

### §6. Measurements at different times

| Label | Subject | Lean entry |
| --- | --- | --- |
| `l:goodtimes` | Retained time lists and replacement measure | [`l_goodtimes`](NewtonI/Pins/Close.lean#L1404), [`l_goodtimes_list`](NewtonI/Pins/PaperTimes.lean#L57), [`books_eventual`](NewtonI/Pins/PlanSelect.lean#L87) |
| `l:pinmoments` | Moments with selected coordinates | [`l_pinmoments`](NewtonI/Pins/PaperMoments.lean#L52), [`times_and_moments`](NewtonI/Pins/PaperMoments.lean#L61) |
| `p:coordinates` | Ordinary measurements and the combined statement | [`p_coordinates_ordinary`](NewtonI/Coordinates/Faces.lean#L88), [`coordinates_and_deep`](NewtonI/Coordinates/Paper.lean#L52) |
| `p:deep` | Deep pair coordinate change | [`p_deep`](NewtonI/Coordinates/Deep.lean#L80) |
| `p:aggregate` | Aggregate penalty probability | [`p_aggregate`](NewtonI/Descent/Paper.lean#L26), [`aggregate_bound`](NewtonI/Descent/Aggregate.lean#L67) |
| `l:earlydepth` | Very early deep passages | [`l_earlydepth`](NewtonI/Early/Paper.lean#L61) |
| `l:slowtransfer` | Response after deleting a slow bridge | [`l_slowtransfer`](NewtonI/Slow/Paper.lean#L61) |
| `p:restore` | Restoring the bridge, including the uniform choice | [`p_restore`](NewtonI/Restore/Paper.lean#L33), [`p_restore_uniform`](NewtonI/Restore/Paper.lean#L65) |
| `p:vol` | Integration in tree coordinates | [`p_vol`](NewtonI/Tree/Paper.lean#L85) |

### §7. Cycle gains in volume

| Label | Subject | Lean entry |
| --- | --- | --- |
| `l:hardpredict` | Predictor for a hard edge | [`l_hardpredict`](NewtonI/Predict/Paper.lean#L60) |
| `l:pack` | Separated pieces of a tree | [`l_pack`](NewtonI/Rough/Pack.lean#L22) |
| `p:rough` | Volume on the comparison tree | [`p_rough`](NewtonI/Rough/Paper.lean#L18) |
| `p:usecoarse` | Application of the comparison estimate | [`p_usecoarse`](NewtonI/Coarse/Paper.lean#L71) |
| `p:singlechord` | A prescribed pair and a chord | [`p_singlechord`](NewtonI/Single/Paper.lean#L39) |

### §8. Probability of first failures

| Label | Subject | Lean entry |
| --- | --- | --- |
| `l:treesum` | Counting trees with weights | [`l_treesum`](NewtonI/Count/Rule.lean#L32) |
| `p:start` | Initial exclusions | [`p_start`](NewtonI/Start/Paper.lean#L80) |
| `l:chordfactor` | Extra chord factors | [`l_chordfactor`](NewtonI/Count/Chord.lean#L61) |
| `p:plain` | Graph sums, then the product law | [`p_plain`](NewtonI/Plain/Paper.lean#L32), [`p_plain_iid`](NewtonI/Run/Paper.lean#L25) |
| `p:singles` | One prescribed pair, then the product law | [`p_singles`](NewtonI/Singles/Paper.lean#L42), [`p_singles_iid`](NewtonI/Run/Singles.lean#L41) |
| `p:seedprob` | A specified subgraph | [`p_seedprob`](NewtonI/Seed/Probability.lean#L108), [`p_seedprob_on`](NewtonI/Seed/Probability.lean#L83) |
| `p:velocitytests` | Three velocity tests | [`p_velocitytests`](NewtonI/Speed/Paper.lean#L65) |
| `p:repeatloc` | An approach repeated in time | [`p_repeatloc`](NewtonI/Retry/Paper.lean#L84) |
| `l:lag` | Separated-time integral | [`l_lag`](NewtonI/Lag/Theorem.lean#L61) |
| `p:twolarge` | Two large weights on a cycle | [`p_twolarge`](NewtonI/Spread/Paper.lean#L52) |
| `l:anchoraccurate` | Approximation from one large pair | [`l_anchoraccurate`](NewtonI/Anchor/Accurate.lean#L83) |
| `l:anchorvolume` | Volume at a large pair | [`l_anchorvolume`](NewtonI/Anchor/Volume.lean#L108) |
| `l:onechord` | A further encounter | [`l_onechord`](NewtonI/Chord/One.lean#L82) |
| `p:nearanglecycle` | Cycle through a nearby angle | [`p_nearanglecycle`](NewtonI/Near/Paper.lean#L68) |
| `p:interval` | The interval test | [`p_interval`](NewtonI/Interval/Paper.lean#L102) |
| `l:twoint` | Two additional times, split into low and high cases | [`lower_total`](NewtonI/Joined/Volume.lean#L143), [`upper_total`](NewtonI/Joined/Volume.lean#L154) |
| `l:pairkernel` | Pair kernel with a charged coefficient and a fixed coefficient | [`l_pairkernel`](NewtonI/Occupy/Paper.lean#L48), [`l_pairkernel_graph`](NewtonI/Occupy/FixedPaper.lean#L130) |
| `l:improvedtwo` | Two tests sharing a vertex | [`lemma_3_28_improvedtwo`](NewtonI/TwoChords/DoubleImproved.lean#L43) |
| `l:intlow` | Integral for low weights | [`l_intlow`](NewtonI/Duo/Integral.lean#L52) |
| `l:inthigh` | Integral with one large weight | [`l_inthigh`](NewtonI/Duo/Integral.lean#L64) |
| `p:cycles` | Cycle test probabilities | [`p_cycles`](NewtonI/Duo/Paper.lean#L71) |

### §9. Removal of stops and the laws

| Label | Subject | Lean entry |
| --- | --- | --- |
| `p:rates` | One high-probability set with the original labels | [`p_rates`](NewtonI/Rates/Paper.lean#L78) |
| `p:limits` | Wasserstein and energy conclusions from label control | [`proposition_limits`](NewtonI/Energy/Proposition.lean#L65) |
| `p:tv` | One-time and path laws | [`p_tv_revised`](NewtonI/RevisedPaths.lean#L115), [`p_tv_of_label_rate`](NewtonI/RevisedPaths.lean#L94), [`proposition_tv`](NewtonI/TV/Proposition.lean#L95) |
| `p:extreme` | Minimum separation, largest speed and joint tail | [`p_extreme`](NewtonI/Extreme/Paper.lean#L56) |

## Reading the independent statement

Three small equivalences clarify the metrics and indexing in [the target](NewtonI/Specification.lean). The quadratic cost uses the Euclidean norm on six coordinates. Squaring each label's time supremum gives the supremum of that label's squared error by nonnegativity. The set of distances for ordered distinct pairs agrees with the set for pairs in increasing order. The following examples were checked separately with just the independent statement imported. They can be copied into a Lean file after the build.

```lean
import NewtonI.Specification

open Set NewtonI.Specification
variable {n : ℕ} {T : ℝ}

example (x y : Phase) :
    dist (embed x) (embed y) ^ 2 = ‖x.1-y.1‖^2 + ‖x.2-y.2‖^2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  rfl

example (Φ : ℝ → Phase → Phase) (x : State n) :
    labelError Φ T x =
      (∑ i, ⨆ t : Icc (0:ℝ) T,
        (‖(atTime t x i).1 - (Φ t (x i)).1‖ +
         ‖(atTime t x i).2 - (Φ t (x i)).2‖) ^ 2) / n := by
  unfold labelError
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.iSup_pow_of_ne_zero (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (by decide : (2 : ℕ) ≠ 0)

example (x : State n) :
    pmin T x = sInf {r | ∃ i j : Fin n, i < j ∧ ∃ t ∈ Icc 0 T,
      ‖(atTime t x i).1 - (atTime t x j).1‖ = r} := by
  unfold pmin
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨i,j,ne,t,ht,h⟩
    rcases ne.lt_or_gt with ij | ji
    · exact ⟨i,j,ij,t,ht,h⟩
    · exact ⟨j,i,ji,t,ht,(norm_sub_rev _ _).trans h⟩
  · rintro ⟨i,j,lt,t,ht,h⟩
    exact ⟨i,j,lt.ne,t,ht,h⟩
```
