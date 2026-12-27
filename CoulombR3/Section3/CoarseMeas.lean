import CoulombR3.Section3.CoarseSearch
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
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

def required (p : Tape H) (a b : H.verts) :=
  (∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ budget w B C*brush n) ∧
  (j.short a b →
    (∀ y, roughPathPin q.tree j.tree x s(a,b) y → ‖(p.1 y).2.1‖ ≤ budget w B C*brush n) ∧
    ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ budget w B C*brush n ∧
      j.door B L (budget w B C) (budget w B C*brush n) a b p t)

lemma required_m (a b : H.verts) :
    MeasurableSet {p : Tape H | j.required w B C L p a b} := by
  let R := budget w B C
  let η := R*brush n
  have gap₁ : MeasurableSet {p | ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ η} := by
    simpa only [and_true] using j.joint_m B L a b η (RoughWitness.static True)
  have gap₂ := j.joint_m B L a b η (j.door_witness B L R η a b)
  have m : MeasurableSet {p : Tape H | ∀ y, roughPathPin q.tree j.tree x s(a,b) y →
      ‖(p.1 y).2.1‖ ≤ η} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => ?_
    have u : Measurable fun p : Tape H => p.1 y := (measurable_pi_apply y).comp measurable_fst
    exact measurableSet_le u.snd.fst.norm measurable_const
  by_cases h : j.short a b
  · simp only [required,h,true_implies]
    exact gap₁.inter (m.inter gap₂)
  simp only [required,h,false_implies,and_true]
  exact gap₁

lemma cut_eq {t : ℝ} (ht : t ∈ Icc 0 B.T) : cutTime B t = t :=
  congrArg Subtype.val (projIcc_of_mem ((Kick.zero B).1.trans (Kick.zero B).2)
    (show t ∈ Kick.span B from ⟨(Kick.zero B).1.trans ht.1,ht.2⟩))

lemma together (p : Tape H) (g : j.globalAt w B C L p.2 p.1) (a b : H.verts) :
    j.contact w B C L p.2 p.1 a b ↔ j.required w B C L p a b := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun d => ?_⟩
    obtain ⟨_,_,_,u,t,ht,r,e⟩ := k d
    refine ⟨u,t,ht,r,?_⟩
    unfold door
    rw [cut_eq B ht]
    exact e
  rintro ⟨h,k⟩
  refine ⟨h,fun d => ?_⟩
  obtain ⟨u,t,ht,r,e⟩ := k d
  unfold door at e
  rw [cut_eq B ht] at e
  exact ⟨fun y _ => (g y).1,fun _ _ y _ => (g y).1,fun y _ => (g y).2.2,u,t,ht,r,e⟩

theorem joint : MeasurableSet {p : Tape H | p.1 ∈ j.event w B C L p.2} := by
  have e : {p : Tape H | p.1 ∈ j.event w B C L p.2} =
      {p : Tape H | j.globalAt w B C L p.2 p.1} ∩
      {p : Tape H | ∀ a b, j.ask a b → j.required w B C L p a b} := by
    ext p
    simp only [mem_inter_iff,event,mem_ofPred_eq]
    exact and_congr_right fun g => forall_congr' fun a => forall_congr' fun b =>
      imp_congr_right fun _ => j.together w B C L p g a b
  rw [e]
  refine (j.global_m w B C L).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => j.required_m w B C L a b

end Board

end
end CoulombR3.Section3.TreeVolume
