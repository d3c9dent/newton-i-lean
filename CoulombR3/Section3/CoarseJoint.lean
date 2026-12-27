import CoulombR3.Section3.CoarseBoard
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 470000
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

abbrev Tape (H : Full n) := (H.verts → RoughPin) × PhasePoint

def phase (p : Tape H) (y : H.verts) :=
  (roughArrayForest q.tree j.tree x (running B j.tree x j.marks p.1) (Kick.zero B) ∅ p.1).vertexPhase
    L (Kick.zero B) (fun _ => p.2) y

def path (p : Tape H) (y : H.verts) :=
  roughOrbit q.tree j.tree x L (running B j.tree x j.marks) (Kick.zero B) (fun _ => p.2) p.1 y

lemma input_m (y : H.verts) :
    Measurable fun a : (H.verts → RoughPin) × ℝ => (running B j.tree x j.marks a.1).force y a.2 :=
  ((roughIncident_inputs q.tree j.tree x (flags j.marks) (fun _ => force n B.T)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn)
    (fun _ => force_m _ _)).2.1 y)

lemma extend_m {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (f : X → ℝ → Z) (m : Measurable fun a : X × ℝ => f a.1 a.2) :
    Measurable fun a : (X × Y) × ℝ => f a.1.1 a.2 :=
  m.comp (show Measurable fun a : (X × Y) × ℝ => (a.1.1,a.2) from measurable_fst.fst.prodMk measurable_snd)

lemma current_m (y : H.verts) :
    Measurable fun a : Tape H × ℝ => (running B j.tree x j.marks a.1.1).force y a.2 := extend_m (Y:=PhasePoint) (fun p => (running B j.tree x j.marks p).force y) (j.input_m B y)

lemma phase_m (y : H.verts) : Measurable fun p => j.phase B L p y :=
  rough_pulse_phase_measurable q.tree j.tree x (fun p : Tape H => running B j.tree x j.marks p.1)
    (j.current_m B) L (Kick.zero B) ∅ Prod.fst (fun p _ => p.2)
    (fun y => (measurable_pi_apply y).comp measurable_fst) (fun _ => measurable_snd) y

lemma path_m (y : H.verts) {t : ℝ} (ht : t ∈ Kick.span B) :
    Measurable fun p => j.path B L p y t :=
  L.pulse_flow_measurable (g:=fun p : Tape H => (running B j.tree x j.marks p.1).force y)
    (j.current_m B y) (fun p => (running B j.tree x j.marks p.1).integrable y)
    measurable_const measurable_const (fun _ => Kick.zero B) (fun _ => ht) (j.phase_m B L y)

lemma path_c (p : Tape H) (y : H.verts) :
    ContinuousOn (j.path B L p y) (Kick.span B) :=
  (L.flow (Kick.zero B) ((running B j.tree x j.marks p.1).integrable y)).continuousOn _

lemma path_speed (y : H.verts) (R : ℝ) :
    MeasurableSet {p | ∀ t ∈ Kick.span B, ‖(j.path B L p y t).2‖ ≤ R} := by
  let f (t : Kick.span B) (p : Tape H) := ENNReal.ofReal (‖(j.path B L p y t).2‖ - R)
  have hf (t : Kick.span B) : Measurable (f t) :=
    ((j.path_m B L y t.property).snd.norm.sub measurable_const).ennreal_ofReal
  have hf' (p : Tape H) : Continuous (fun t => f t p) :=
    ENNReal.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp (j.path_c B L p y)).snd.norm.sub continuous_const)
  have h := measurable_iSup_of_lowerSemicontinuous hf (fun p => (hf' p).lowerSemicontinuous)
  have he : {p | ∀ t ∈ Kick.span B, ‖(j.path B L p y t).2‖ ≤ R} = {p | (⨆ t, f t) p ≤ 0} := by
    ext p
    simp only [mem_ofPred_eq,iSup_apply,iSup_le_iff,Subtype.forall,f]
    simp only [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero,sub_nonpos]
  rw [he]
  exact measurableSet_le h measurable_const

lemma global_m : MeasurableSet {p : Tape H | j.globalAt w B C L p.2 p.1} := by
  simp only [globalAt,roughGlobal,ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun y => MeasurableSet.inter
    (((measurable_pi_apply y).comp measurable_fst) (good_m ..)) ?_
  apply MeasurableSet.inter ((j.phase_m B L y) measurableSet_closedBall)
  simpa only [ofPred_forall,path,Kick.span] using j.path_speed B L y (budget w B C)

end Board

end
end CoulombR3.Section3.TreeVolume
