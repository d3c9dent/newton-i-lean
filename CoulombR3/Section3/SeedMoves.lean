import CoulombR3.Section3.SeedTerminal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {O : Observation r B A D₀ Z M₀ n} {a : Route r H} {η₁ : ℝ}

variable (O : Observation r B A D₀ Z M₀ n) (tab : Tables r B U A d bM n)
include tab

lemma move_known (D I : Full n) (η b₀ : ℝ) (k : ℕ) :
    Known fun y => Reduction.Move n η r.α b₀ (Section3.total B A (labels O.hn (O.hc y)))
      r.g k D I := by
  have s := O.surveyed tab
  let w (y : O.S) := Section3.total B A (labels O.hn (O.hc y))
  have m : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, Measurable fun y => w y e :=
    fun e he => s.costB (fixed_label O.hn O.hc (SimpleGraph.not_isDiag_of_mem_edgeSet ⊤ he))
  let E := Reduction.edges I \ Reduction.edges D
  have b (e) (he : e ∈ E) := m e (I.edgeSet_subset
    ((Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp he).1))
  unfold Reduction.Move
  refine Known.either (Known.take fun u _ => Known.some fun v => ?_) ?_
  · by_cases h : (⊤ : SimpleGraph (Fin n)).Adj u v
    · refine ((Known.const (s(u,v) ∉ D.edgeSet)).both ((Known.lt
          (measurable_const (a:=(n:ℝ)^η)) (m s(u,v) h)).both
            (Known.const (I = D ⊔ (⊤ : SimpleGraph (Fin n)).subgraphOfAdj h)))).congr fun _ => ?_
      exact ⟨fun a => ⟨h,a⟩,fun ⟨_,a⟩ => a⟩
    simp only [h,IsEmpty.exists_iff]
    exact Known.const _
  refine (Known.const _).both ((Known.const _).both ((Known.const _).both
    ((Known.const _).both (Known.both ?_ ?_))))
  · refine Known.each ?_
    intro e he
    exact Known.le measurable_const (b e (by simpa only [E,Finset.mem_sdiff] using he))
  let f (y : O.S) e := e ∈ E ∧ w y e < (n:ℝ)^b₀
  apply Known.bits f
  · intro e
    by_cases h : e ∈ E
    · exact (Known.const _).both (Known.lt (b e h) measurable_const)
    simp only [f,h,false_and]; exact Known.const _
  intro x y t u
  have eq : E.filter (fun e => w x e < (n:ℝ)^b₀) = E.filter (fun e => w y e < (n:ℝ)^b₀) := by
    ext e; rw [Finset.mem_filter,Finset.mem_filter]; exact t e
  convert (congrArg Finset.card eq).symm.le.trans
    (show (E.filter (fun e => w x e < (n:ℝ)^b₀)).card ≤ 100*(r.g+1)^2 from by
      convert u using 2; congr 1; ext e; simp only [E,Finset.mem_sdiff]) using 2
  congr 1; ext e; simp only [E,Finset.mem_sdiff]

lemma terminal_known (D : Full n) (η b₀ : ℝ) (k : ℕ) :
    Known fun y => Terminal r B A b₀ η k (labels O.hn (O.hc y)) D :=
  (Known.const _).both ((Known.const _).both
    ((Known.const _).both (Known.all fun I => (move_known O tab D I η b₀ k).neg)))

end
end CoulombR3.Section3.Specification
