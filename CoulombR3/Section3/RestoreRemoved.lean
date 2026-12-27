import CoulombR3.Section3.RestoreSmall
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

namespace Basic
variable (g : Basic w B U M ε d Z D A η k b c T)
include g

lemma slack' (j) (hj : j < w.J) :
    1000*(ε+w.ν (c.slot+1)) < w.lo c.slot j ∧ w.lo c.slot j < w.hi c.slot j ∧
    w.hi c.slot j < (w.q c.slot).chi/10000 :=
  slack g.tiny g.l.valid hj

lemma band :
    10*w.ν (c.slot+1) ≤ (w.q c.slot).chi/2 ∧ 10*w.ν (c.slot+1) ≤ (w.q c.slot).a/2 ∧
    2*ε ≤ η ∧ 100*w.ν (c.slot+1) < η := by
  obtain ⟨p,l,u⟩ := g.slack' 0 w.active
  have k := (largest w c.slot 0).trans g.large
  have vp := (w.q (c.slot+1)).hnu_pos
  change 0 < w.ν (c.slot+1) at vp
  let q := w.q c.slot
  have t := q.hnu_lt
  have r : (w.q c.slot).chi < (w.q c.slot).a := by
    rw [LocalTestParams.a_eq]
    unfold LocalTestParams.chi; linarith [q.hnu_pos]
  exact ⟨by linarith [g.tiny.1],by linarith [g.tiny.1],by linarith [g.tiny.1],by linarith [g.tiny.1]⟩

lemma light (m : H.Adj x y) (a : 0 ≤ Y)
    (h : Pins.weight B A (PinMoment.edge H T.size T.l.one s(x,y)) ≤ P.N^η)
    (h' : Pins.weight B A (PinMoment.edge H T.size T.r.one s(x,y)) ≤ Q.N^η) :
    mild P Q x.val y.val η (w.ν (c.slot+1)) Y := by
  intro s hs u hu
  have b := g.l.phys
  have b' := g.r.phys
  change Pins.weight B A (labels T.size T.l.one s(x.val,y.val)) ≤ _ at h
  change Pins.weight B A (labels T.size T.r.one s(x.val,y.val)) ≤ _ at h'
  rw [T.l.size,physical_price b _ _ g.ap m.ne] at h
  rw [T.r.size,physical_price b' _ _ g.ap m.ne] at h'
  have arc := uIcc_subset_Icc hs hu
  unfold kick
  rw [intervalIntegral.integral_sub
    ((one_cont T.l _ _).mono (arc.trans PinMoment.left)).intervalIntegrable
    ((one_cont T.r _ _).mono (arc.trans PinMoment.right)).intervalIntegrable]
  apply (norm_sub_le ..).trans
  apply (add_le_add (ordinary_charge b g.left m.ne h (PinMoment.left hs) (PinMoment.left hu))
    (ordinary_charge b' g.right m.ne h' (PinMoment.right hs) (PinMoment.right hu))).trans
  unfold unitCost
  linarith only [show 0 ≤ 8*Y*drag (w.ν (c.slot+1)) n by unfold drag; positivity]

lemma middle (a : 0 ≤ Y) (y₁ : Stays P Q x.val Y) (y₂ : Stays P Q y.val Y)
    (m : H.Adj x y) (p : c.π.middle = some s(x,y)) :
    mild P Q x.val y.val η (w.ν (c.slot+1)) Y := by
  refine by_mass (x:=x) (y:=y) T m.ne a y₁ y₂ ?_
  have q := ((g.est 0 w.active).deleted s(x.val,y.val) m).2.2
    (g.l.chosenD s(x,y) p) (g.r.chosenD s(x,y) p)
  exact q.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le g.hn1.le (by linarith [g.band.2.1])) (by norm_num))

lemma minor (a : 0 ≤ Y) (y₁ : Stays P Q x.val Y) (y₂ : Stays P Q y.val Y)
    (f : c.forest.Adj x y) (p : ¬Live c x y) :
    mild P Q x.val y.val η (w.ν (c.slot+1)) Y := by
  have np : ¬ c.R.Adj x y := fun r => p ⟨f,.inl r⟩
  have nm := mt (g.l.main s(x,y) f np).mp (show s(x,y) ∉ c.strong from fun m => p ⟨f,.inr m⟩)
  have m : H.Adj x y := g.inc f
  obtain ⟨r,l,w₀⟩ := g.listed f np
  refine by_moment (x:=x) (y:=y) T m.ne a _ y₁ y₂ (g.stamp m) (g.away f np).1 ?_
  exact (((g.est 0 w.active).forest s(x.val,y.val) m (g.l.seen s(x,y) f) r l w₀).1 nm).trans
    (Real.rpow_le_rpow_of_exponent_le g.hn1.le (by linarith [g.band.1]))

end Basic

end
end CoulombR3.Section3.Restoration
