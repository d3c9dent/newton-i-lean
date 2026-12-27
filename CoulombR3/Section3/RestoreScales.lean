import CoulombR3.Section3.RestoreEdges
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

/-- Largest b over the whole list. -/
def top (w : Coordinates.Range) := w.p.nu / 10^8

lemma largest (w : Coordinates.Range) (i j : ℕ) : w.hi i j ≤ top w := by
  induction j with
  | zero =>
    have p : w.ν i ≤ w.p.nu := (w.mono.antitone (Nat.zero_le i)).trans_eq w.start
    unfold Range.hi wide top
    exact div_le_div_of_nonneg_right p (by norm_num)
  | succ j h =>
    have a : 0 < w.ν i := levels_pos w.ha w.p.hnu_pos _ _
    obtain ⟨l,r,_⟩ := fine_bounds w.ha a w.g j
    have f : w.hi i (j+1) = w.lo i j /100000 := by
      unfold Range.hi Range.lo fine wide; rfl
    rw [f]
    apply le_trans _ h
    unfold Range.lo Range.hi
    linarith

lemma start_top (w : Coordinates.Range) : w.hi 0 0 = top w := by
  unfold Range.hi top
  rw [w.start]
  unfold wide; rfl

lemma lam_cap (w : Coordinates.Range) : top w < 2*w.p.lam := by
  unfold top; linarith [w.p.hnu_lt,w.p.hlam_pos]

lemma slack (e : w.Tiny ε) (hi : i ≤ w.g) (hj : j < w.J) :
    1000*(ε+w.ν (i+1)) < w.lo i j ∧ w.lo i j < w.hi i j ∧
    w.hi i j < (w.q i).chi/10000 := by
  let l := powers e i hi
  let t : Fin w.J := ⟨j,hj⟩
  have a := l.eps_nu_lt_a_div t
  refine ⟨?_,l.ha_le_b t,l.b_lt_chi_div t⟩
  change 1000*(l.ε+l.ν') < l.a t
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) l.G) (add_nonneg l.hε_pos.le l.hν_pos.le)
  linarith [l.hε_pos,l.hν_pos]

def coarse (w : Coordinates.Range) (H : Full n) (m : Mode H) :=
  if Given H m = none then top w else 2*w.p.lam

lemma coarse_bounds (w : Coordinates.Range) (H : Full n) (m : Mode H) :
    top w ≤ coarse w H m ∧ coarse w H m ≤ 2*w.p.lam := by
  unfold coarse; split <;> simp [le_of_lt (lam_cap w)]

def activeTime (c : Scene H) (x y : H.verts) :=
  if c.R.Adj x y then c.L.anchor x else pin (c.t s(x.val,y.val))

def Pinned (P Q : GroupSystem n) (c : Scene H) :=
  ∀ x y, c.forest.Adj x y →
    dy P Q x.val y.val (activeTime c x y) = 0 ∧ dw P Q x.val y.val (activeTime c x y) = 0

def Live (c : Scene H) (x y : H.verts) :=
  c.forest.Adj x y ∧ (c.R.Adj x y ∨ s(x,y) ∈ c.strong)

structure Duo (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b : ℕ) (c : Scene H) (T : Twin P Q) : Prop where
  legal : c.Legal w
  l : Data w B U M ε d Z D A k b c T.size T.l.one
  r : Data w B U M ε d Z D A k b c T.size T.r.one
  acc : Account w B A k c T.size T.l.one
  acc' : Account w B A k c T.size T.r.one
  fixed : Pinned P Q c

end
end CoulombR3.Section3.Restoration
