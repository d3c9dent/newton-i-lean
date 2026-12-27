import CoulombR3.Section3.SeedRoute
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

theorem choose_route (cmp : ExactLocked r B A ε D₀ Z b₀ k n)
    (w : Request r B A ε D₀ Z b₀ k i hn hc (.specified J ξ cut))
    (l : Lane P B U r.p A d bM)
    (small : Pins.rankH (Pins.actualF (labels hn hc) r.ν) H < r.g)
    (ask : Allowed r B A hn hc cut) :
    ∃ a : Route r H, a.mode = .specified J ξ cut ∧ a.Compatible B U A ε D₀ Z b₀ k hn hc := by
  obtain ⟨q,s,len,lk,fix⟩ := cmp w
  let F := H.edgeSet ∩ (Pins.actualF (labels hn hc) r.ν : Set _)
  let S := {e ∈ H.coe.edgeSet | matched B U (r.q i) (edge H hn hc e)}
  have f : ∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ F :=
    fun _ h => ⟨fun u => ⟨h,u⟩,And.right⟩
  have p : SeedInfo r B A b₀ k hn hc J cut := w.permit
  obtain ⟨I,η,_,done⟩ := p.done
  have con := (transfer_seed J r.ha done).2.2.2.1
  obtain ⟨X,Y,_,_,_,_,stay,_,long,_⟩ := s.info
  have h : Held s.tree J := ⟨held_request w s,long⟩
  have u : delta q J F < r.g := by
    rw [excess_eq s.tree h con s.sub.2 inter_subset_left f] at small
    exact lt_of_le_of_lt (Nat.le_add_left ..) small
  refine ⟨⟨q,i,F,S,J,ξ,cut,s.gen.sound,s.nd,s.eq,s.choice,s.sub.1,s.sub.2,s.tree,
    stay _ _ (.refl _) ξ.property,w.slot,inter_subset_left,fun _ h => h.1,
    (rank_eq w s l f).symm.trans_lt small,u,con,h,lk,len,kept w s l inter_subset_left f,fix⟩,
    rfl,w,s,f,?_,ask⟩
  exact fun _ h _ => ⟨fun m => ⟨edgeSet_mono s.sub.2 (edgeSet_mono s.sub.1 h),m⟩,And.right⟩

namespace Route
variable {a : Route r H}
lemma Compatible.rank (v : a.Compatible B U A ε D₀ Z b₀ k hn hc) :
    Pins.rankH (Pins.actualF (labels hn hc) r.ν) H =
      seedRank29 (Pins.actualF (labels hn hc) r.ν) (a.J.map H.hom) + delta a.q a.J a.F :=
  excess_eq a.tree a.held a.conn a.span a.dist v.2.2.1
end Route

end
end CoulombR3.Section3.Specification
