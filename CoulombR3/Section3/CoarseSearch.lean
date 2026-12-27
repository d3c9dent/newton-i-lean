import CoulombR3.Section3.CoarseJoint
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
namespace Board
variable (j : Board q x) (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ) (L : RoughSpatialField)

lemma joint_forall {I Ω : Type} [MeasurableSpace Ω] [Fintype I]
    (f : I → Ω → ℝ → Prop) (h : ∀ i, RoughWitness (f i)) :
    RoughWitness fun p t => ∀ i, f i p t := by
  suffices z : ∀ s : Finset I, RoughWitness fun p t => ∀ i ∈ s, f i p t by
    simpa using z Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (RoughWitness.static (Ω:=Ω) True)
  | @insert i s _ ih => simpa only [Finset.forall_mem_insert] using (h i).conj ih

def cutTime (B : ExtendedBackground) (t : ℝ) :=
  (Set.projIcc _ _ ((Kick.zero B).1.trans (Kick.zero B).2) t).val

def door (R η : ℝ) (a b : H.verts) (p : Tape H) (t : ℝ) : Prop :=
  ∀ u v, roughOnHard q.tree j.tree x (flags j.marks) s(a,b) u v →
    Kick.speed n (p.1 v) * |t-(p.1 v).1| ≤ R *
      ‖(j.path B L p u (cutTime B t)).1 - (j.path B L p v (cutTime B t)).1‖ + η

lemma door_witness (R η : ℝ) (a b : H.verts) : RoughWitness (j.door B L R η a b) := by
  have c (p : Tape H) (v : H.verts) :
      Continuous (fun t => (j.path B L p v (cutTime B t)).1) :=
    ((continuousOn_iff_continuous_domRestrict.mp
      (j.path_c B L p v)).comp continuous_projIcc).fst
  have m (t : ℝ) (v : H.verts) :
      Measurable (fun p => (j.path B L p v (cutTime B t)).1) :=
    (j.path_m B L v (Set.projIcc _ _ ((Kick.zero B).1.trans (Kick.zero B).2) t).property).fst
  unfold door
  apply joint_forall; intro u; apply joint_forall; intro v
  by_cases h : roughOnHard q.tree j.tree x (flags j.marks) s(a,b) u v
  · simp only [h,true_implies]
    refine RoughWitness.le (fun t => ?_) (fun p => ?_) (fun t => ?_) (fun p => ?_)
    · have g : Measurable fun p : Tape H => p.1 v := (measurable_pi_apply v).comp measurable_fst
      exact ((speed_m n).comp g).mul (measurable_const.sub g.fst).abs
    · exact continuous_const.mul (continuous_id.sub continuous_const).abs
    · exact (measurable_const.mul ((m t u).sub (m t v)).norm).add measurable_const
    · exact (continuous_const.mul ((c p u).sub (c p v)).norm).add continuous_const
  simp only [h,false_implies]
  exact RoughWitness.static True

def gap (a b : H.verts) (p : Tape H) (t : ℝ) :=
  ‖(j.path B L p a t).1-(j.path B L p b t).1‖

lemma joint_m (a b : H.verts) (η : ℝ) {P : Tape H → ℝ → Prop} (h : RoughWitness P) :
    MeasurableSet {p | ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ η ∧ P p t} := by
  have sub : Icc 0 B.T ⊆ Kick.span B := Icc_subset_Icc_left (Kick.zero B).1
  have e := h.hit (gap:=j.gap B L a b) (η:=η) MeasurableSet.univ B.hT.le
    (fun t ht => ((j.path_m B L a (sub ht)).fst.sub (j.path_m B L b (sub ht)).fst).norm)
    (fun p => (((j.path_c B L p a).fst.sub (j.path_c B L p b).fst).norm.mono sub))
  simpa only [mem_univ,true_and] using e

end Board

end
end CoulombR3.Section3.TreeVolume
