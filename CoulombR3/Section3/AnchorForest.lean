import CoulombR3.Section3.AnchorMount
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

include num vc panel l₀ att u
lemma forest : h.slot.val.val ∈ a.q.order.forest.edgeSet := by
  have m := l₀.realizes vc
  obtain ⟨_,s⟩ := panel.lit.view.chart.restore H a.mode
  have p : 1 < (n:ℝ) := by linarith [panel.size]
  have v : Restoration.top r < mu₀ := by
    unfold Restoration.top
    linarith [nu num,scales_lt,mu₁_pos]
  by_contra no
  have z := m.small s.tiny panel.pos a.turn h.slot.val no
  rw [m.physical_copy.size,←price_eq hn hc B A (a.turn.ne _)] at z
  have j : name e = s((a.turn.child h.slot.val).val,(a.turn.father h.slot.val).val) := by
    rw [←h.label_at att,label,a.turn.names];rfl
  have f : Section3.weight B A e ≤ (n:ℝ)^Restoration.top r := by
    rw [←name_cost B A hn hc,j];exact z
  exact (Real.rpow_lt_rpow_of_exponent_lt p v).not_ge (u.peak.trans f)

lemma untagged (j : Core a.q a.J) (no : j ≠ h.slot) : ¬tagged a.F a.q j.val := by
  intro tag
  have m := l₀.realizes vc
  obtain ⟨_,s⟩ := panel.lit.view.chart.restore H a.mode
  obtain ⟨v⟩ := s.window.lane P m.prefixes 0 (Nat.zero_le _)
  rw [r.initial] at v
  have z := (v.tests.fusion _ ((m.tags hn hc _).mp tag)).2.1
  rw [m.physical_copy.size] at z
  have f : label a.q j.val ∈ (a.J.map H.hom).edgeSet := by
    rw [Subgraph.edgeSet_map]; exact ⟨_,j.2,rfl⟩
  rw [omega_weight m.prefixes.first (by rw [m.physical_copy.size];exact panel.size)
    panel.pos _] at z
  have x := u.next _ f (h.distinct att _ no)
  have p : 1 < (n:ℝ) := by linarith [panel.size]
  have t : mu₁ < 1/3-5*r.p.nu := by linarith [nu num,mu₁_small]
  exact (Real.rpow_lt_rpow_of_exponent_lt p t).not_ge (z.trans x)

include rel in
lemma difference (j : Core a.q a.J) (no : j ≠ h.slot) :
    ‖z₂.1 j.val-TreeVolume.truth a.turn (project a.q t₀) P j.val‖ ≤ VelocityTest.shift a := by
  have m := l₀.realizes vc
  have pn : 0 < (n:ℝ) := by linarith [panel.size]
  by_cases d : lost a.q j.val
  · have p : 0 < insideCost a.q a.J := Finset.card_pos.mpr
      ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,j.property⟩⟩
    rw [VelocityTest.shift,ite_eq_right p.ne']
    exact cell_near (boxScaleP0_pos pn) (rel.free j.val d)
  have l : j.val.val ∉ a.q.order.R.edgeSet := fun b =>
    h.untagged num vc panel l₀ att u j no (m.pair_tag _ b)
  rw [rel.kept j.val (not_not.mp d),datum,ite_eq_right (fun g => l g.1),sub_self,norm_zero]
  exact shift_nn _ pn
end Mount

end
end CoulombR3.Section3.Anchor
