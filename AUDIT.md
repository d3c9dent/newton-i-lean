# Verification of Newton-I

## Statement and scope

[Specification.lean](NewtonI/Specification.lean) is a self-contained mathematical target importing only Mathlib. It contains the equations, the sampling law, the observation maps and [the complete proposition](NewtonI/Specification.lean#L196). [SpecificationProof.lean](NewtonI/SpecificationProof.lean) proves the closed theorem `NewtonI.Specification.verified : NewtonI.Specification.TheoremA`. The assumptions about the initial probability density occur inside that universally quantified proposition.

The challenge for review is the mathematical correspondence of this target to the intended claim. Kernel checking covers the Lean statements and their proofs. This audit supplies definitions and an index for checking the correspondence. It does not certify every line of prose by translation or imply external peer review.

| Input | Value |
| --- | --- |
| Reference manuscript SHA-256 | `909cd6e2d409ce5ff7fc4336ca41b2508e4e65cf22299804c56dd302c9a9483c` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc2` |
| Lean commit | `97c12b4b3a30da846df0acb6ea9bedffa21428ea` |
| Mathlib commit | `9f5e3ee2890d150b4b0cd169c90365256c03287b` |
| Source and configuration digest | `b3314bff7381c94fb45a89bc24ba4a45fe135cfdd4620f3a4f024409528c13a9` |

[The input list](audit/inputs.sha256) covers the 3,298 local library modules, the three build configuration files and the verification code. To compute the source and configuration digest, use the input lines for the library modules and build configuration files, sorted by relative path. Each line contains the lowercase SHA-256 value, two spaces, the path and a newline. The digest is SHA-256 of those UTF-8 bytes. The verification code is hashed separately in the same list, so it can evolve without changing this identifier for the proof.

| Library | Modules | Role |
| --- | ---: | --- |
| NewtonI | 1,719 | Attractive dynamics, proof, independent statement and example |
| CoulombR3 | 1,568 | Shared estimates, geometric and graph arguments and integration machinery |
| ColdMeanField | 11 | Transitive support libraries |

All local modules are reachable from `NewtonI`. The 1,579 local dependencies outside the NewtonI tree are already required by `NewtonI.Independent`. The CoulombR3 sources were checked byte for byte against their original release copy.

## Mathematical checks

* **Physical dynamics.** The vector field uses the negative inverse-square force and sums over labels other than the receiving label. The time horizon is the supremum over regular motions with distinct positions. The separately defined observing maps agree with every regular solution before failure. The proof includes measurability, lifetime zero at an initial coincidence, and continuation past the observation time on the good event.
* **Initial and continuum laws.** The sample is a finite product of Lebesgue densities. The limiting density is smooth on the time strip, has unit mass, solves the transport equation with the attractive field, and is the law transported by the stated characteristics. The density is chosen before the observation time. [FiniteObservables](NewtonI/Specification.lean#L102) gives a common bound on the support, probability normalization for every sample size and time, integrability of the velocity marginal at each spatial point, and integrability of both continuum energy expressions. The comparison uses the Euclidean norm for the gradient bound in the explicit time window.
* **Joint event.** One particle threshold and one triple of constants apply to the permutation-invariant event, every label count and every tail level. In the label error each label has its own time supremum. For Wasserstein distance the infimum includes all couplings, and the bound includes finiteness of the infimum. Euclidean phase distance induces the uniform metric on continuous paths. The potential error compares positive magnitudes.
* **Failure and laws.** Failure by the observation time sends every observed label to an isolated point. It also contributes to the error probability for path convergence. Total variation uses a supremum over measurable sets. The weak limits use all bounded continuous test functions. The failure and surviving extreme events are disjoint and Borel.
* **Concrete example.** [Warm.full_window](NewtonI/Warm.lean) applies the theorem to a single smooth triaxial density at the full explicit time. The normalized radial profile, polynomial shift, distinct spatial variances, conditional moments and symmetry obstruction are checked [in Lean](NewtonI/Warm/). Its joint event is nonempty and has probability tending to one in the stated sense.

## Kernel and dependency checks

The verification uses [CheckStatement.lean](audit/CheckStatement.lean), [Axioms.lean](audit/Axioms.lean) and [Replay.lean](audit/Replay.lean). The first prints 129 theorem signatures with their axiom reports and the principal mathematical definitions. The second visits constants by **owning module** so that private and generated declarations are included. It also checks that the target's 57 local declarations all belong to the independent specification.

| Root | Local declarations in its dependency graph | Local modules in that graph | Skipped dependencies |
| --- | ---: | ---: | ---: |
| `NewtonI.theorem_A` | 27,460 | 2,418 | 0 |
| `NewtonI.independent_physical_phases` | 27,686 | 2,430 | 0 |
| `NewtonI.Specification.verified` | 27,787 | 2,432 | 0 |

The actual dependency graph includes `Run.success_iid`, the two exterior estimates on the original labels, the three diagonal branches, the pin moment estimate, the aggregate bound, the two cycle integrals, `Rates.p_rates`, `Rates.limits_and_tv` and `Extreme.p_extreme`. The audit enforces the presence of 45 such declarations in each of the three graphs.

[DependencyPaths.lean](audit/DependencyPaths.lean) searches the local references in declaration types and bodies, starting at `NewtonI.Specification.verified`. Of the 129 named checkpoints, **89 are reachable**, including the root, and **40 are separate results**. In `verification/<run>/paths.log`, `ROUTE` shows one shortest chain of direct references. `OTHER` identifies a separately checked theorem such as a graph theorem, an example or a more general presentation of an estimate. A shared mathematical argument can occur in two statements even if one does not invoke the other. For instance, the main proof uses the individual exterior and diagonal branches and the book selection bound. The three combined statements `p_outside_closed`, `p_diag_uniform_closed` and `l_goodtimes_list` are available separately.

* There are **48,662 distinct local declarations**, including **36,025 theorems**. All 129 named axiom queries return exactly `propext`, `Classical.choice` and `Quot.sound`. There are no local axiom declarations.
* The replay starts with Mathlib and reads the local compiled modules as data. The first pass verifies **48,615 safe declarations**, including every theorem, with the execution helpers absent. A second pass checks **47 compiler-generated definitions**, consisting of 42 partial `_unsafe_rec` definitions and 5 unsafe `ctorIdx._impl` definitions. They retain their original safety flags and are checked both separately and together. None occurs in a main proof graph. The final kernel environment is checked against every distinct local declaration, including bodies, binder annotations and regenerated recursor rules.
* **Controls.** For each of the 47 companions, the verification requires kernel rejection of an ill-formed type, a wrong body, and a safe alias referring to the companion. It also checks acceptance of the safe alias using the parent definition. For the 42 recursive companions, it tests rejection when the recursive block is removed. These checks concern declaration typing and the safety boundary. No termination claim is made for generated execution code.
* Across separate import branches, the reader finds 95 identical copies and one additional proof of the same theorem, `CoulombR3.Section2.eventually_const_mul_rpow_le`, in [Paths](CoulombR3/Section2/Paths.lean#L218) and [Remainder](CoulombR3/Section2/Remainder.lean#L32). The second proof is also checked under a fresh in-memory name.
* Starting at the safe declarations and the extra proof, the traversal of **121,393** distinct constants includes referenced Mathlib and Lean declarations. It finds only the same three axioms. This traversal reads actual constants independently of the stored axiom summaries.

The dependency source includes two ordinary proved lemmas named `admit` in [SpeedCover](CoulombR3/Section3/SpeedCover.lean#L70) and [SpreadAdmit](CoulombR3/Section3/SpreadAdmit.lean#L55). Their uses are applications of those declarations. The kernel and axiom checks also cover these files.

## Build and reproducibility

The checked release uses the source and configuration digest above. The SHA-256 of [the complete input manifest](audit/inputs.sha256) is `3f37db4de9af13d10176edde5ab6219e95c36504338f480dac1bf20610538e67`. The verification was run on arm64 macOS with the pinned Lean release and two threads. Both the development tree and the separate release build passed `lake build NewtonI`. All nine external dependencies matched the revisions in the lock file. The release search path contained the nine package libraries, the release library and the toolchain, with no path back to the development tree.

The isolated build started with the locked external package caches and **zero local project artifacts**. Its first stage compiled 3,288 modules from source. The second stage added ten modules for the independent statement, the example and the fixed kernel estimate, and rebuilt two updated entry points, `NewtonI.Independent` and `NewtonI`. Together the build logs account for all 3,298 local modules. The final build completed 24,977 Lake jobs. Warnings include deprecated syntax, names, unused arguments and linter suggestions. The signatures, axiom reports, local reference paths and declaration replay logs matched byte for byte between the release and the development tree.

The verification code checks the input manifest, graph reachability, locked dependency revisions, the build artifact set, named theorems, axiom dependencies, key paths and the replay counts. In local control runs it detected a changed source, an unimported source even with an updated digest, an unauthorized import in the standalone statement, missing references, an unexpected axiom and incomplete replay reports. See the [build and verification instructions](README.md#verify).

**The additional single build passed on 27 December 2026.** A second isolated directory started with the complete snapshot of all 3,298 library modules and zero local build artifacts. The command `python3 scripts/verify.py --skip-cache --compact` produced a build log entry and a compiled module for every local source. The log recorded 24,977 Lake jobs. The complete verification took 9,558.9 seconds. There were 1,628 warning lines. The same four verification logs matched both the two-stage build and the original project. These runs used the pinned external caches. They did not test a network download from an empty cache.

After this run started, two verification files, `audit/Replay.lean` and `scripts/export_check.py`, gained the optional full export. The earlier manifest had SHA-256 `0a4ac806462607f12a44d167b5b37c193bd8595d8105a8cb170601544c8eece1`. The library sources, build configuration and main verification driver remained unchanged. Both export modes were tested with the published scripts. The named export reproduced the same SHA-256.

After the single build passed, the verification scripts from [the initial release](https://github.com/d3c9dent/newton-i-lean/commit/5b2f41253bbfe5faf81428b4197f9e18e907928e) were run on the fresh artifacts using `python3 scripts/verify.py --skip-cache`. This took 195.1 seconds and checked all 3,307 input hashes. No library module was rebuilt. The results again matched the original project, the two-stage build and the single build. The following hashes identify the common logs in these runs.

| Log | SHA-256 |
| --- | --- |
| `axioms.log` | `0809c1c48790f65c39f1d4bc4471d887f6492b1eed68c8791aecb1bfadd2d5dc` |
| `paths.log` | `9448ee32e6b2e715e8aadcb631e832981d5111592a1b272527e2b56b725f4aa3` |
| `replay.log` | `de5738ddf072078ef40e893c08ab6e7912519ffc939097dc0fc09a59e10bbdfe` |
| `statement.log` | `137730bcb7ef5b593aaddf37535ce5c35102f0d437946fb702fedd5d15248713` |

## Exported proof checks

[The export driver](scripts/export_check.py) runs five programs from the pinned toolchain. All five returned status zero on **both** exports. The two checks use the same proof sources and common infrastructure, including the export format. The program count does not measure the number of independent implementations.

| Scope | Roots | Theorem records including dependencies | Declarations including constructors and recursors | Bytes |
| --- | ---: | ---: | ---: | ---: |
| Named statements | 129 | 77,395 | 100,778 | 1,180,646,272 |
| All safe local declarations and the additional proof | 48,616 | 92,667 | 122,305 | 1,601,964,127 |

* Named export SHA-256 is `d5f0b5d267a5c101fca1839dfb51497d726b628cc854d0e93b14126b2da05948`.
* Full export SHA-256 is `b67efa8d457162537e7524124111f691267781502edf80dc05f542795c00bf79`.

The full inventory contains 36,026 local theorem proof terms, including the additional proof. Both exports contain only safe declarations and the three stated axioms. Each named theorem occurs with a proof term. The type node of `NewtonI.Specification.verified` references exactly `NewtonI.Specification.TheoremA`. Run with `--keep-export` to retain the generated file. These identifiers describe the tested exports, including the particular ordering of expressions.

A separate local traversal read all 28,521,693 expression records of the full export directly. It recovered the three local graph sizes above, the 57 declarations of the target, and all 238 distinct edges on the recorded shortest paths. The traversal of direct references produced 121,393 declarations. Adding complete inductive and quotient groups gave 122,305 declarations. The 912 additions were all recursors. Starting instead at the 129 named theorems, the complete groups gave exactly the same set of 100,778 names and declaration kinds as the named export.

| Program and mode | Named export | Full export |
| --- | ---: | ---: |
| `leanchecker-paranoid --from-export` | Accepted | Accepted |
| `nanoda_bin` | 100,778 | 122,305 |
| `con-leche --verified` | 97,424 | 118,468 |
| `con-ron --verified` | 97,424 | 118,468 |
| `lean4lean --import` | 97,421 | 118,465 |

These are the counts each program printed. The named export includes 1,740 constructors and 1,614 recursors, and the full one includes 1,995 constructors and 1,842 recursors. Subtracting those entries gives the two counts printed by the `--verified` programs. The counts printed by `lean4lean` are smaller by three. The local declaration replay and the export inventory use explicit names to check coverage.

In a separate control, all five programs accepted an export of `Nat.add_comm`. Replacing its proof index with an expression of the wrong type produced a nonzero exit from every program. The default Lean kernel and the two programs in `--verified` mode reported a type mismatch. On that deliberately malformed proof, `nanoda_bin` hit an assertion and `lean4lean` emitted a panic. The latter two outcomes are counted only as nonzero exits. None of these diagnostics occurred on the project exports.

## Proof organization and adaptations

The formal proof uses the fixed parameters and terminal estimates at the places where they are consumed. The statements of the intermediate deterministic comparisons naturally include prefix hypotheses. The final statements discharge the associated probability estimates under the original initial law.

- **Sections 1–4.** The proof reuses the graph calculus, concentration tools and estimates independent of the sign of the force. The attractive binary comparison and estimates for high speeds are established for Newtonian histories. See [binary transfer](NewtonI/Transfer/Proposition.lean), [physical tests](NewtonI/Physical/Local.lean) and [rank selection](NewtonI/Selection/Extract.lean).
- **Section 5.** The exterior proof compares two histories with common initial data outside the measured vertices. The two histories keep their own markings, rank budgets and witnesses. The exterior rank increments coincide, and a common stopping rule reserves room for both. The position supersolution is $N^2$. The selected diagonal expansion uses the smaller base rank as reference and restricts the sums to common reachable grades. A joint edge inside the graph is paid once. See [the two certificates](NewtonI/Outside/Dual.lean), [the supersolution](NewtonI/Outside/Direct.lean) and [the common series](NewtonI/Diagonal/CommonSeries.lean).
- **Section 6.** The main proof chooses [an adjacent gap in the scales](NewtonI/Pins/Layer.lean#L99) for each witness graph and [builds the reduction](NewtonI/Pins/Plan.lean#L98). The [trace records](NewtonI/Pins/Ledger.lean#L57) include every forest edge of each relevant chord walk. The [moving set](NewtonI/Pins/PlanWindows.lean#L51) combines prescribed edges, internal marked edges and those forest edges. The [time estimates](NewtonI/Pins/ReadTime.lean#L30) impose the interquartile condition on the recorded weak edges in both the ordinary and replacement cases. The replacement time measure can have mass greater than one. The proof first resamples with an auxiliary law of equal mass and then compares to the full replacement product. The aggregate tail estimate enters the first-failure proof. See [the selection estimate used in Theorem A](NewtonI/Pins/PlanSelect.lean#L87), [the combined list formulation](NewtonI/Pins/PaperTimes.lean#L57), [deep measurements](NewtonI/Coordinates/Deep.lean) and [aggregate bounds](NewtonI/Descent/Paper.lean).
- **Sections 7 and 8.** A harmonic continuation inside an unused comparison core gives a globally defined auxiliary predictor. The estimates on the physical arc preserve the uncut force. The two-time argument uses the actual large-edge weight to split the ranges. For a fixed comparison distortion there is a [uniform kernel coefficient](NewtonI/Occupy/FixedPaper.lean) with the dyadic upper endpoint included. The integration proof also allows growing comparison costs. It uses the explicitly charged coefficient $W^{16}$ in [Duo](NewtonI/Duo/Funds.lean), where $W=b^{a}$ and $a$ is `Anchor.amount`. The [exponent budget](NewtonI/Anchor/Wallet.lean) pays for these powers in the choice of the small scale.
- **Section 9.** [The first-failure bound](NewtonI/Run/Success.lean) and [the label rate](NewtonI/Rates/Labels.lean) supply the hypotheses for the transport, energy and law estimates. [The final event](NewtonI/Conclusion/Event.lean) incorporates the extremes with a common exponent and common constants.

## Manuscript index

The 74 rows link to 97 named declarations and follow the labelled results in the source version identified above. Each link goes to a Lean declaration. Multiple declarations may split cases of a result. Some are general statements, some are specializations to the scales used in the proof, and some present the estimates in a different form. The index does not assert that every named wrapper is an ancestor of Theorem A or that the prose and formal derivations are identical. [CheckStatement](audit/CheckStatement.lean) checks the axioms of every declaration linked in the table.

### Main statement

| Label | Subject | Lean entry |
| --- | --- | --- |
| `thm:main` | Independent phases and the bundled initial density | [`independent_physical_phases`](NewtonI/Independent.lean#L81), [`theorem_A`](NewtonI/TheoremA.lean#L24) |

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
| `p:tv` | Time and path laws from label control | [`proposition_tv`](NewtonI/TV/Proposition.lean#L95) |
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
