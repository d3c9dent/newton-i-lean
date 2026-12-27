# Newton-I in Lean 4

A formal proof of **The short-time Newtonian mean-field limit with independent initial data**. The physical particles follow the attractive inverse-square law with no cutoff. Their initial phases have the product law of a single smooth, compactly supported probability density on six-dimensional phase space.

## Revised results

[RevisedStatement.lean](NewtonI/RevisedStatement.lean) imports only [Specification.lean](NewtonI/Specification.lean), which in turn imports only Mathlib. The definitions of the equations, lifetime, observed laws and sampling measure can be inspected independently of the proofs. The two new entry points in `NewtonI.Specification.Review` are available through `import NewtonI`.

| Result | Statement | Proof |
| --- | --- | --- |
| Theorem A | [`TheoremA_revised`](NewtonI/RevisedStatement.lean#L51) | [`theorem_A_revised`](NewtonI/RevisedPaths.lean#L76) |
| One-time and path laws | [`PropositionTV`](NewtonI/RevisedStatement.lean#L87) | [`p_tv_revised`](NewtonI/RevisedPaths.lean#L115) |

[`statement_iff`](NewtonI/RevisedPaths.lean#L72) proves equivalence with the [original Theorem A](NewtonI/Specification.lean#L196), whose proof is [`NewtonI.Specification.verified`](NewtonI/SpecificationProof.lean#L164). The proof of the total variation proposition starts from the [labelled error estimate](NewtonI/Rates/Labels.lean#L34). It derives the rate under the independent initial law and [keeps its exponent](NewtonI/RevisedPaths.lean#L94).

The main entry point with explicit hypotheses is [`NewtonI.independent_physical_phases`](NewtonI/Independent.lean#L81). Its five arguments are the density and proofs of compact support, smoothness, nonnegativity almost everywhere and unit mass. The bundled formulation is [`NewtonI.theorem_A`](NewtonI/TheoremA.lean#L24). The abstract graph results [Theorems B and C](NewtonI/Graphs.lean) are available separately.

## What the theorem gives

The proof constructs a smooth Vlasov–Poisson solution on an explicit positive time window. The solution is chosen before the observation time $T$. [The finiteness result](NewtonI/Specification.lean#L102) supplies uniform compact support and integrability of the continuum energy expressions. For each $0<T\le T_0$ and $0<\varepsilon<1/12$, it provides $c,d,C>0$ and one particle threshold $N_0\ge2$ independent of $k$ and $z$. The quantitative estimates hold for every $N\ge N_0$.

* With probability at least $1-CN^{-d}$ a single symmetric Borel event gives regular motion past $T$, mean squared uniform label error at most $N^{-1+\varepsilon}$ and two-sided quadratic Wasserstein bounds $cN^{-1/6} \le W_2 \le CN^{-1/6}$ both at every time and on path space. The sum of the absolute kinetic and potential energy errors is at most $N^{-1/2+\varepsilon}$ throughout the interval. The same event controls $(N p_{\min})^{-1}+v_{\max}^2$ by $N^\varepsilon$.
* For $1\le k\le N$, the time-uniform total variation error of the first $k$ phases is at most $CN^{-d}+C\sqrt{kN^{-1/2+\varepsilon/2}}$. Loss of regularity sends all labels to an isolated cemetery state.
* Fix an integer $k\ge1$ and let $N\to\infty$ through $N\ge k$. The first $k$ paths converge in probability under the original coupling in the uniform norm, counting failure as an error. Their laws converge weakly to the product characteristic law. For **every** $N\ge\max(2,k)$ the path laws have total variation distance one, including counts below $N_0$.
* For all $z\ge1$, the sum of the failure probability and the probability of survival with $\max\{(Np_{\min})^{-1},v_{\max}^2\}>z$ is at most $CN^{-d}+C/z$.

### Inspect the definitions

| Mathematical object | Definition in the standalone statement | Proof in the development |
| --- | --- | --- |
| Independent sampling and explicit time horizon | [Product law](NewtonI/Specification.lean#L31), [window](NewtonI/Specification.lean#L34) | [Density](NewtonI/Statement/Density.lean) |
| Attractive convolution, equation and characteristics | [Field](NewtonI/Specification.lean#L95), [Vlasov equation](NewtonI/Specification.lean#L112) | [Continuum](NewtonI/Statement/Continuum.lean) |
| Particle equations, omission of self force and continuation | [Force](NewtonI/Specification.lean#L47), [lifetime](NewtonI/Specification.lean#L54), [flow](NewtonI/Specification.lean#L72) | [Particles](NewtonI/Statement/Particles.lean) |
| Simultaneous event and uniform label errors | [Label error](NewtonI/Specification.lean#L142), [event](NewtonI/Specification.lean#L146) | [Event](NewtonI/Statement/Event.lean) |
| Empirical measure and quadratic Wasserstein distance | [Empirical measure](NewtonI/Specification.lean#L127), [cost over all couplings](NewtonI/Specification.lean#L131) | [Transport](NewtonI/Statement/Transport.lean) |
| Kinetic energy and positive potential magnitude | [Particles](NewtonI/Specification.lean#L87), [continuum](NewtonI/Specification.lean#L96) | [Energy](NewtonI/Statement/Energy.lean) |
| Laws with a cemetery state, convergence and total variation | [Time marginals](NewtonI/Specification.lean#L166), [limits for fixed labels](NewtonI/RevisedStatement.lean#L24), [path laws](NewtonI/RevisedStatement.lean#L38) | [Laws](NewtonI/Statement/Laws.lean) |
| Failure and the extreme event | [Failure](NewtonI/Specification.lean#L156), [surviving extreme event](NewtonI/RevisedStatement.lean#L45), [tail inequality](NewtonI/RevisedStatement.lean#L68) | [Extreme](NewtonI/Extreme/Paper.lean) |

The [triaxial example](NewtonI/Warm.lean) uses the full time window. The [normalization, moments and symmetry arguments](NewtonI/Warm/) are proved separately.

## Build

Install [elan](https://github.com/leanprover/elan) and Git. The repository pins Lean 4.37.0-rc2 and a specific Mathlib commit. The build needs network access on first use to obtain the toolchain and locked dependencies.

```sh
git clone https://github.com/d3c9dent/newton-i-lean.git
cd newton-i-lean
lake exe cache get
lake build NewtonI
lake env lean audit/CheckStatement.lean
lake env lean audit/DependencyPaths.lean
```

To inspect both revised statements and the original theorem, put the following in a Lean file.

```lean
import NewtonI.RevisedPaths

open NewtonI.Specification.Review

#print TheoremA_revised
#print PropositionTV
#print TVConclusion
#print FixedLabels
#print FixedLimits
#check statement_iff
#print axioms theorem_A_revised
#print axioms p_tv_revised

#print NewtonI.Specification.TheoremA
#print axioms NewtonI.Specification.verified
#check @NewtonI.independent_physical_phases
#print NewtonI.Specification.FiniteObservables
#print NewtonI.Statement.OneSample
#print NewtonI.Statement.FixedPaths
#print axioms NewtonI.independent_physical_phases
```

## Verify

The verification scripts use Python 3.9 or later and the standard library. To verify the source hashes and the local import graph without building, run `python3 scripts/verify.py --sources-only`.

On a fresh clone, **before** creating `.lake`, the following command downloads the dependency cache, builds the local sources, inspects the theorem statements, audits axiom use and replays all local declarations with the Lean kernel over Mathlib. Compiler-generated execution helpers are checked separately after the safe declarations.

```sh
python3 scripts/verify.py --fresh --compact
```

The optional `--compact` flag saves disk space by deleting generated setup files for finished modules in a new build. With the dependencies already installed, run `python3 scripts/verify.py --skip-cache`. To export the named proof terms and check them with the kernel programs bundled with the pinned toolchain, run

```sh
python3 scripts/export_check.py
```

For the broader check, the following command first replays the library over Mathlib. It exports all safe local declarations and the second proof of a repeated theorem. It confirms that every name in the replay inventory appears in the export and runs the same kernel programs.

```sh
python3 scripts/export_check.py --all-local
```

Each check writes logs under `verification/`. The main verification produces `paths.log` with reference chains from each revised proof to the named checkpoints. A checkpoint can lie on both paths, on one or on neither. The default thread count is two. The export includes transitive dependencies and may require significant additional memory and disk space. Use `--checkers leanchecker-paranoid nanoda_bin` for just these two checks, or `--keep-export` to retain the generated file.

[The audit report](AUDIT.md) records the source version, verification scope, proof adaptations and results. [NewtonI.lean](NewtonI.lean) imports the whole development. The included [CoulombR3](CoulombR3/) and [ColdMeanField](ColdMeanField/) sources are the transitive local dependencies required to build this project.
