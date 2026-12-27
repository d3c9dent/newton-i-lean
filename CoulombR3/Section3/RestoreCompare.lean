import CoulombR3.Section3.RestoreStandard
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

lemma Standard.primitive (s : Standard w B U M ε d Z D A η C k b n) (cur : Curvature B)
    (h : Duo w B U M ε d Z D A k b c T) (a : 0 ≤ Y) (v : Held P Q H Y) :
    Residual B P Q H (aim η (w.ν (c.slot+1)) Y n) := by
  have g := s.data h
  exact fun x _ h₁ _ h₂ => (g.primitives cur s.cp s.all a v x _ h₁ _ h₂).trans
    ((s.fee c.slot h.l.valid).2 η Y g.band.2.2.2 a)

theorem Standard.compare (s : Standard w B U M ε d Z D A η C k b n) (cur : Curvature B)
    (h : Duo w B U M ε d Z D A k b c T) (a : s₀ ∈ common P Q) (zero : err P Q x s₀ = 0)
    {J : SimpleGraph H.verts} (sub : J ≤ H.coe) (con : J.Connected)
    {K : ℝ} (kp : 0 ≤ K) (cross : Bridges P Q c J (K*boxScaleP0 n η)) :
    Held P Q H (finalCost w B Z k b K * boxScaleP0 n η) := by
  obtain ⟨Y,y,held,i,t,ht,eq⟩ := maximum T x
  let v := w.ν (c.slot+1)
  have pp := boxScaleP0_pos (d:=η) T.l.positive
  have qa : 0 ≤ aim η v Y n := by unfold aim fraction; positivity
  have h₀ := h.reach s.dp qa (s.primitive cur h y held) (mul_nonneg kp pp.le) sub con cross a zero i ht
  rw [eq,aim,← mul_assoc (2*(width D n+1)),← mul_assoc ((2*w.g:ℕ):ℝ)] at h₀
  have r := absorb y pp.le (s.fee _ h.l.valid).1 h₀
  intro z u hu
  apply (held z u hu).trans
  apply r.trans
  unfold finalCost
  exact le_of_eq (by ring)

lemma Standard.pay (s : Standard w B U M ε d Z D A η C k b n) (cur : Curvature B)
    (h : Duo w B U M ε d Z D A k b c T) (a : s₀ ∈ common P Q) (zero : err P Q x s₀ = 0)
    {J : SimpleGraph H.verts} (sub : J ≤ H.coe) (con : J.Connected)
    {K : ℝ} (kp : 0 ≤ K) (cross : Bridges P Q c J (K*boxScaleP0 n η)) :
    Residual B P Q H (aim η (w.ν (c.slot+1)) (finalCost w B Z k b K * boxScaleP0 n η) n) := by
  have v := s.compare cur h a zero sub con kp cross
  exact s.primitive cur h ((phase_nn P Q x s₀).trans (v x s₀ a)) v

end
end CoulombR3.Section3.Restoration
