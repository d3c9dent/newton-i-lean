import CoulombR3.Section3.SpreadWindows
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {e : LocalEdge P} {Y₁ Y₂ : Set ℝ}
    (tab : Pins.Timetable P B U r.base A d bM)

variable (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
  (win : Windows B A hn hc S₀)
  (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))

def Exempt (a : Route r H) (B : ExtendedBackground) (U : Pins.Calibration)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (e : Sym2 (Fin n)) :=
  Pins.weak B U r.base (labels hn hc e) → e ∉ a.q.order.paths

namespace Windows
include tab vc g in
lemma legal (pb : lim r.g k η ≤ b) (x : Exempt a B U hn hc win.outer) :
    a.Legal B U A k b hn hc (win.book a) := by
  refine ⟨rfl,rfl,a.slot,vc.1.gap,?_,?_⟩
  · exact (card_edges _).trans_le (g.done.2.2.2.2.1.trans pb)
  intro j _ _
  change MeasurableSet (win.target j) ∧ Pins.weight B A (labels hn hc j) / 20 ≤
    (Pins.lawOf B A (labels hn hc j)).real (win.target j) ∧
    (Pins.governed B U r.base (labels hn hc) H k (win.book a) j →
      win.target j ⊆ Pins.mid B A (labels hn hc j))
  by_cases e : j = win.outer
  · subst j
    rw [win.outer_eq]
    exact ⟨win.funded.1,win.funded.2,fun h => (x h.2.2 h.1).elim⟩
  by_cases f : j = win.inner
  · subst j
    rw [win.inner_eq]
    exact ⟨win.other.1,win.other.2,fun _ => win.mid⟩
  rw [target,ite_eq_right e,ite_eq_right f]
  have u := qualify (tab.law (labels hn hc j)) (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨u.1,u.2,fun _ => Subset.rfl⟩

lemma meets (v : a.Legal B U A k b hn hc (win.book a))
    (m : t₀ ∈ a.useTimes B U A d bM Z k b hn hc (win.book a))
    {j : Sym2 (Fin n)} (u : j ∈ (a.J.map H.hom).edgeSet) :
    t₀ j ∈ win.target j := by
  have h := Subgraph.edgeSet_mono (mapped_le a.J) u
  exact (Pins.cut_spec v.2.2 h (m.1 _ h).1).1 ((Set.Finite.mem_toFinset _).mpr u)

lemma finds (v : a.Legal B U A k b hn hc (win.book a))
    (cy : loopSet ⊤ S₀) (sub : (↑S₀ : Set _) ⊆ (a.J.map H.hom).edgeSet)
    (wp : ∀ e ∈ S₀, 0 < Section3.total B A (labels hn hc) e)
    (test : ((n:ℝ)^(2*a₁))⁻¹ ≤ cycleSpan (qtime B A (labels hn hc)) S₀ ⟨_,win.left⟩ *
      cycleMinWeight (Section3.total B A (labels hn hc)) S₀ ⟨_,win.left⟩)
    (m : t₀ ∈ a.useTimes B U A d bM Z k b hn hc (win.book a)) :
    Found a B A a₁ (trials r) hn hc t₀ := by
  have h := win.meets v m (sub win.left)
  have i := win.meets v m (sub win.right)
  rw [win.outer_eq] at h
  rw [win.inner_eq] at i
  have z := win.gap _ h _ i
  rw [le_abs] at z
  rcases z with z|z
  · exact actual_gap cy sub _ test wp win.left win.right z
  exact actual_gap cy sub _ test wp win.right win.left (by linarith)
end Windows

end
end CoulombR3.Section3.Spread
