import CoulombR3.Section3.RestoreScales
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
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

namespace Duo
variable (h : Duo w B U M ε d Z D A k b c T)
include h

lemma fit : duration P Q ≤ B.T := (min_le_left ..).trans (prefix_info h.l.phys.first).2.2.2
omit h in
lemma hn1 (_h : Duo w B U M ε d Z D A k b c T) : 1 < (n:ℝ) := by
  exact_mod_cast (show 1 < n by have := T.size; omega)
omit h in
lemma inc (_h : Duo w B U M ε d Z D A k b c T) : c.forest ≤ H.coe := deleteEdges_le _
lemma stamp (m : H.Adj x y) : pin (c.t s(x.val,y.val)) ∈ common P Q :=
  ⟨le_max_right ..,max_le (le_min (h.l.times _ m) (h.r.times _ m)) T.ha⟩
lemma anchor : c.L.Fits (duration P Q) :=
  h.legal.tree.fits T.ha (fun i hi => le_min (h.l.anchors i hi).2 (h.r.anchors i hi).2)
    (fun _ _ m => le_min (h.l.times _ (h.inc m)) (h.r.times _ (h.inc m)))
lemma pair (a : c.R.Adj x y) :
    Slow T s(x.val,y.val) (w.ν (c.slot+1)) := by
  have l := pair_low (e:=s(x,y)) h.l.pairs a
  have r := pair_low (e:=s(x,y)) h.r.pairs a
  rw [T.l.size] at l; rw [T.r.size] at r
  exact ⟨by simpa using (show H.Adj x y from h.inc (h.legal.sub a)).ne,l,r⟩
lemma away (f : c.forest.Adj x y) (r : ¬ c.R.Adj x y) :
    dy P Q x.val y.val (pin (c.t s(x.val,y.val))) = 0 ∧
    dw P Q x.val y.val (pin (c.t s(x.val,y.val))) = 0 := by
  simpa only [activeTime,ite_eq_right r] using h.fixed x y f

lemma active (a : Live c x y) : c.R.Adj x y ∨
    matched B U (w.q c.slot) (edge H T.size T.l.one s(x,y)) := by
  by_cases r : c.R.Adj x y
  · exact .inl r
  exact .inr ((h.l.main s(x,y) a.1 r).mpr (a.2.resolve_left r))

lemma local_edge (a : Live c x y) :
    (edge H T.size T.l.one s(x,y)).initialScale ≤ P.N^(-(1/3:ℝ)+(w.q c.slot).nu) ∨
    matched B U (w.q c.slot) (edge H T.size T.l.one s(x,y)) := by
  rcases h.active a with r|g
  · apply Or.inl
    refine (pair_low h.l.pairs r).trans (Real.rpow_le_rpow_of_exponent_le
      (by rw [T.l.size]; exact h.hn1.le) (add_le_add_right ?_ _))
    exact w.mono.antitone (Nat.le_succ _)
  exact Or.inr g

end Duo

end
end CoulombR3.Section3.Restoration
