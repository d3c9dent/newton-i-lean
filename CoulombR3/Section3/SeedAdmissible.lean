import CoulombR3.Section3.SeedTickets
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
variable {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {r : Coordinates.Range}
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
variable {I₀ : Full n} 

variable {X : Type} [MeasurableSpace X] {P : X → GroupSystem n}
    {c : ∀ x, (P x).cls = fun _ => 0} {t₁ : X → Pins.Times n}

lemma clocks_known (z : Surveyed B U r A d bM P) (a : Route r H) (k : ℕ)
    (mt : Measurable t₁) :
    Known fun x => Admissible r B U bM d A k a.i (t₁ x) a.q.order.paths H (labels hn (c x)) := by
  let f x := labels hn (c x)
  have h : Known fun x => ∀ j ∈ H.edgeSet, t₁ x j ∈ Pins.domain B (f x j) ∧
    ((Pins.centred B U A (f x j) → t₁ x j ∈ Pins.centralBand B U (f x j) ((P x).N^d)) ∧
    (Pins.recent B U r.base (f x j) → t₁ x j ∈ Pins.recentBand B A (f x j)) ∧
    (Pins.enforced B U A (f x j) (r.ν a.i) False → t₁ x j ∈ Pins.centralBand B U (f x j) bM) ∨
      j ∉ a.q.order.paths ∧ ((f x j).dStar B.Tbar).real univ ≤ (P x).N^(-(r.q a.i).a/2)) := by
    refine Known.each fun j m => ?_
    have u := fixed_edge hn c m
    have t := (measurable_pi_apply j).comp mt
    exact (z.domainB u t).both ((((z.centredB u).imp (z.centralB u t (z.number.pow_const d))).both
      (((z.recentB u).imp (z.recentWindow u t)).both ((z.enforcedB u _ False).imp
        (z.centralB u t measurable_const)))).either
      ((Known.const _).both (Known.le (z.dprice u) (z.number.pow_const _))))
  have w : Known fun x => ∀ j ∈ H.edgeSet, j ∈ Pins.loopSupport H k → j ∈ a.q.order.paths →
      Pins.weak B U r.base (f x j) → t₁ x j ∈ Pins.mid B A (f x j) := by
    refine Known.each fun j m => ?_
    have u := fixed_edge hn c m
    exact (Known.const _).imp ((Known.const _).imp
      ((z.weakB u).imp (z.midB u ((measurable_pi_apply _).comp mt))))
  exact ((z.gapB H a.i).both (h.both w)).congr fun _ =>
    ⟨fun u => ⟨u.1,u.2.1,u.2.2⟩,fun u => ⟨u.gap,u.time,u.interior⟩⟩

lemma checked_known (z : Surveyed B U r A d bM P) (hn : 3 ≤ n)
    (c : ∀ x, (P x).cls = fun _ => 0) (a : Route r H) (mt : Measurable t₁) :
    Known fun x => ExteriorCheck a.J B A d (P x) a.q (project a.q (t₁ x)) := by
  refine Known.each fun j _ => ?_
  have t := z.pointB (fixed_edge hn c (mem_label a.span j))
    ((measurable_pi_apply (label a.q j)).comp mt)
  apply t.neg.congr
  intro y
  exact ⟨fun e _ _ => le_of_not_gt e,fun m => not_lt.mpr (m hn (c y))⟩

end
end CoulombR3.Section3.Specification
