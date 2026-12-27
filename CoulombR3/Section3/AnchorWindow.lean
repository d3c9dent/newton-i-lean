import CoulombR3.Section3.AnchorActual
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

variable (tab : Pins.Timetable P B U r.base A d bM)
  (li : Licensed r U P B A) {req : Pins.Request n}
  (legal : a.Legal B U A k b hn hc req) (hit : name e ∈ req.prescribed)
  (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)

include num vc tab li u
lemma central : Pins.centred B U A e := by
  have z := u.peak
  rw [←omega_weight vc.1.phys.first tab.large tab.pos,←tab.size] at z
  have q : 1 ≤ P.N := by linarith [tab.large]
  exact ⟨li e ((Real.rpow_le_rpow_of_exponent_le q (by
    linarith [num.base.1,r.hz,mu₁_pos,scales_lt])).trans z),
    (Real.rpow_le_rpow_of_exponent_le q (by linarith [mu₁_pos,scales_lt])).trans z⟩

include legal hit elig
lemma booked : t₀ (name e) ∈ Pins.centralBand B U e bM := by
  have w := Subgraph.edgeSet_mono (mapped_le a.J) u.mem
  have t := (Pins.cut_spec legal.2.2 w (elig.1 _ w).1).2.2
  have y : labels hn hc (name e) = e := labels_inverse hn hc _
  rw [y] at t
  exact t ⟨central num vc u tab li,.inl hit⟩

lemma near_peak : ∃ F : PulseProfile P e.left e.right,
    U.peak B e = some F ∧ |pin (t₀ (name e))-F.tau| ≤ bM*F.h := by
  obtain ⟨F,f⟩ := (tab.peak e).mpr (central num vc u tab li).1
  exact ⟨F,f,band_pin f (booked num vc u tab li legal hit elig)⟩
end Mount

end
end CoulombR3.Section3.Anchor
