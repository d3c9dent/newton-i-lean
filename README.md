# Newton-I in Lean 4

A formal proof of **The short-time Newtonian mean-field limit with independent initial data**. The physical particles follow the attractive inverse-square law with no cutoff. Their initial phases have the product law of a single smooth, compactly supported probability density on six-dimensional phase space.

**Read the mathematical statement in isolation.** [Specification.lean](NewtonI/Specification.lean#L196) imports only Mathlib. It defines the uncut equations, the maximal forward lifetime, the observing maps, the independent law and the full proposition `NewtonI.Specification.TheoremA`. [SpecificationProof.lean](NewtonI/SpecificationProof.lean#L164) proves `NewtonI.Specification.verified` by connecting those definitions to the main result. This includes agreement of regular trajectories, measurability of the observations and a direct comparison of the two descriptions of all couplings.

The main entry point with explicit hypotheses is [`NewtonI.independent_physical_phases`](NewtonI/Independent.lean#L81). Its five arguments are the density and proofs of compact support, smoothness, nonnegativity almost everywhere and unit mass. The bundled formulation is [`NewtonI.theorem_A`](NewtonI/TheoremA.lean#L24). The abstract graph results [Theorems B and C](NewtonI/Graphs.lean) are available separately.

## What the theorem gives

The proof constructs a smooth Vlasov–Poisson solution on an explicit positive time window. The solution is chosen before the observation time $T$. [The finiteness result](NewtonI/Specification.lean#L102) supplies uniform compact support and integrability of the continuum energy expressions. For each $0<T\le T_0$ and $0<\varepsilon<1/12$, it provides $c,d,C>0$ and one particle threshold. All the following estimates use the same constants.

* With probability at least $1-CN^{-d}$ a single measurable symmetric event gives regular motion past $T$, mean squared uniform label error at most $N^{-1+\varepsilon}$ and two-sided quadratic Wasserstein bounds $cN^{-1/6} \le W_2 \le CN^{-1/6}$ both at every time and on path space. The sum of the absolute kinetic and potential energy errors is at most $N^{-1/2+\varepsilon}$ throughout the interval. The same event controls $(N p_{\min})^{-1}+v_{\max}^2$ by $N^\varepsilon$.
* For $1\le k\le N$, the time-uniform total variation error of the first $k$ phases is at most $CN^{-d}+C\sqrt{kN^{-1/2+\varepsilon/2}}$. For fixed $k \ge 1$, trajectories converge in probability to the independent characteristics with their original labels. The path laws converge weakly and have total variation distance one from the product characteristic law. Loss of regularity sends the labels to an isolated cemetery state.
* For all $z\ge1$, the sum of the failure probability and the probability of survival with either $(Np_{\min})^{-1}>z$ or $v_{\max}^2>z$ is at most $CN^{-d}+C/z$.

### Inspect the definitions

| Mathematical object | Definition in the standalone statement | Proof in the development |
| --- | --- | --- |
| Independent sampling and explicit time horizon | [Product law](NewtonI/Specification.lean#L31), [window](NewtonI/Specification.lean#L34) | [Density](NewtonI/Statement/Density.lean) |
| Attractive convolution, equation and characteristics | [Field](NewtonI/Specification.lean#L95), [Vlasov equation](NewtonI/Specification.lean#L112) | [Continuum](NewtonI/Statement/Continuum.lean) |
| Particle equations, omission of self force and continuation | [Force](NewtonI/Specification.lean#L47), [lifetime](NewtonI/Specification.lean#L54), [flow](NewtonI/Specification.lean#L72) | [Particles](NewtonI/Statement/Particles.lean) |
| Simultaneous event and uniform label errors | [Label error](NewtonI/Specification.lean#L142), [event](NewtonI/Specification.lean#L146) | [Event](NewtonI/Statement/Event.lean) |
| Empirical measure and quadratic Wasserstein distance | [Empirical measure](NewtonI/Specification.lean#L127), [cost over all couplings](NewtonI/Specification.lean#L131) | [Transport](NewtonI/Statement/Transport.lean) |
| Kinetic energy and positive potential magnitude | [Particles](NewtonI/Specification.lean#L87), [continuum](NewtonI/Specification.lean#L96) | [Energy](NewtonI/Statement/Energy.lean) |
| Laws with a cemetery state, convergence and total variation | [Time marginals](NewtonI/Specification.lean#L166), [trajectory errors](NewtonI/Specification.lean#L178), [path laws](NewtonI/Specification.lean#L184) | [Laws](NewtonI/Statement/Laws.lean) |
| Failure and the extreme event | [Disjoint events](NewtonI/Specification.lean#L156), [tail inequality](NewtonI/Specification.lean#L213) | [Extreme](NewtonI/Extreme/Paper.lean) |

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

To check the independent statement and its proof in a Lean file, use

```lean
import NewtonI.SpecificationProof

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

Each check writes logs under `verification/`. The main verification produces `paths.log` with reference chains from the independent proof to the named checkpoints and identifies separately verified results. The default thread count is two. The export includes transitive dependencies and may require significant additional memory and disk space. Use `--checkers leanchecker-paranoid nanoda_bin` for just these two checks, or `--keep-export` to retain the generated file.

[The audit report](AUDIT.md) records the source version, verification scope, proof adaptations and results. [NewtonI.lean](NewtonI.lean) imports the whole development. The included [CoulombR3](CoulombR3/) and [ColdMeanField](ColdMeanField/) sources are the transitive local dependencies required to build this project.
