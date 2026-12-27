-- Adapted from CoulombR3/Section3/LagTest.lean for the attractive comparison field.
import NewtonI.Lag.Propagate
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : Coarse.Kit} {data : RoughFieldData B.Tbar B.T} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

structure Scales (C : ℝ) (p q : V → ℝ) : Prop where
  one : 1 ≤ C
  pos : ∀ i, 0 < p i
  vel : ∀ i, 0 < q i
  le : ∀ i, p i ≤ C*q i
  cap : ∀ i, q i ≤ C

lemma Scales.cp (g : Scales C p q) : 0 < C := zero_lt_one.trans_le g.one

def boxPhase (R : ℝ) (V : Type) :=
  {P : V → PhasePoint | ∀ i, P i ∈ box R R}

def touch (B : Coarse.Kit) (L : RoughSpatialField) (c : Circuit V) (C R : ℝ)
    (p q τ : V → ℝ) :=
  {P ∈ boxPhase R V | ∀ i, diff B L c.pred τ P i ∈ box (C*p i) (C*q i)}

def slice (B : Coarse.Kit) (L : RoughSpatialField) (c : Circuit V) (C R : ℝ)
    (p q τ : V → ℝ) (i : V) :=
  pack B L c τ i '' touch B L c C R p q τ

lemma boxPhase_m : MeasurableSet (boxPhase R V) := by
  simp only [boxPhase,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i box_m

lemma touch_joint : MeasurableSet {t : (V → ℝ) × (V → PhasePoint) |
    t.2 ∈ touch B L c C R p q t.1} := by
  change MeasurableSet {t : (V → ℝ) × (V → PhasePoint) | t.2 ∈ boxPhase R V ∧
    ∀ i, diff B L c.pred t.1 t.2 i ∈ box (C*p i) (C*q i)}
  simp only [ofPred_and,ofPred_forall]
  apply MeasurableSet.inter (measurable_snd (boxPhase_m (R:=R) (V:=V)))
  apply MeasurableSet.iInter
  intro i
  have m (j : V) : Measurable fun t : (V → ℝ) × (V → PhasePoint) =>
      move B L (t.1 i) (t.2 j) :=
    (move_m B L).comp (f:=fun t : (V → ℝ) × (V → PhasePoint) => (t.1 i,t.2 j))
      (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  exact ((m i).sub (m (c.pred i))) box_m

lemma touch_m : MeasurableSet (touch B L c C R p q τ) :=
  (measurable_const (a:=τ) |>.prodMk measurable_id) (touch_joint (p:=p) (q:=q) (c:=c)
    (C:=C) (R:=R) (B:=B) (L:=L))

lemma slice_mp (i : V) (data : RoughFieldData B.Tbar B.T) :
    MeasurableSet (slice B data.field c C R p q τ i) ∧
    volume (touch B data.field c C R p q τ) = volume (slice B data.field c C R p q τ i) := by
  obtain ⟨mp,inj⟩ := pack_mp data c τ i
  have h : MeasurableSet (slice B data.field c C R p q τ i) :=
    (mp.measurable.measurableEmbedding inj).measurableSet_image.mpr touch_m
  exact ⟨h,by rw [←mp.measure_preimage h.nullMeasurableSet,slice,preimage_image_eq _ inj]⟩

def width (c : Circuit V) (q : V → ℝ) (i : V) := max (q i) (q (c.after i))
def least (c : Circuit V) (q : V → ℝ) (i : V) := min (q i) (q (c.after i))
def gap (c : Circuit V) (τ : V → ℝ) (i : V) := |τ (c.after i) - τ i|
def edgeBound (B : Coarse.Kit) (L : RoughSpatialField) (C : ℝ) := gain B L * (C*C)
def range (B : Coarse.Kit) (L : RoughSpatialField) (C : ℝ) := 2 * edgeBound B L C

lemma touching (h : P ∈ touch B L c C R p q τ) (g : Scales C p q) (i : V) :
    ‖P i-P (c.pred i)‖ ≤ edgeBound B L C * q i := by
  obtain ⟨a,b⟩ := box_mem.mp (h.2 i)
  refine (pull_bound B L (τ i) (P i) (P (c.pred i))).trans ?_
  rw [edgeBound,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (gain_pos ..).le
  change max ‖(diff B L c.pred τ P i).1‖ ‖(diff B L c.pred τ P i).2‖ ≤ _
  rw [mul_assoc]
  exact max_le (a.trans (mul_le_mul_of_nonneg_left (g.le i) g.cp.le))
    (b.trans (le_mul_of_one_le_left (mul_nonneg g.cp.le (g.vel i).le) g.one))

lemma near_outer (h : P ∈ touch B L c C R p q τ) (g : Scales C p q) (i : V) :
    ‖P (c.pred i)-P (c.after i)‖ ≤ range B L C * width c q i := by
  have a := touching h g i
  have b := touching h g (c.after i)
  rw [c.before_after] at b
  have u : 0 ≤ edgeBound B L C := mul_nonneg (gain_pos ..).le (mul_self_nonneg _)
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P i) _).trans ((add_le_add b a).trans ?_)
  rw [range,two_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) u)
    (mul_le_mul_of_nonneg_left (le_max_left ..) u)

end
end NewtonI.Lag
