import CoulombR3.Section3.SeedDiagram
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

variable {x : J.verts}

namespace Diagram
variable (j : Diagram q J x) (w : Coordinates.Range) (B : ExtendedBackground) (C : ℝ) (L : RoughSpatialField)

abbrev Tape (J : H.coe.Subgraph) := (J.verts → RoughPin) × PhasePoint

def phase (p : Tape J) (y : J.verts) :=
  (roughArrayForest (twig q J) j.tree x (drive B j.tree x j.marks p.1) (Kick.zero B) ∅ p.1).vertexPhase
    L (Kick.zero B) (fun _ => p.2) y

def path (p : Tape J) (y : J.verts) :=
  roughOrbit (twig q J) j.tree x L (drive B j.tree x j.marks) (Kick.zero B) (fun _ => p.2) p.1 y

lemma input_m (y : J.verts) :
    Measurable fun a : (J.verts → RoughPin) × ℝ => (drive B j.tree x j.marks a.1).force y a.2 :=
  ((roughIncident_inputs (twig q J) j.tree x j.marks (fun _ => force n B.T)
    (a:=-B.Tbar) (b:=B.T) (fun _ p => (force_int _ _ p).integrableOn)
    (fun _ => force_m _ _)).2.1 y)

lemma current_m (y : J.verts) :
    Measurable fun a : Tape J × ℝ => (drive B j.tree x j.marks a.1.1).force y a.2 := Board.extend_m (Y:=PhasePoint) (fun p => (drive B j.tree x j.marks p).force y) (j.input_m B y)

lemma phase_m (y : J.verts) : Measurable fun p => j.phase B L p y :=
  rough_pulse_phase_measurable (twig q J) j.tree x (fun p : Tape J => drive B j.tree x j.marks p.1)
    (j.current_m B) L (Kick.zero B) ∅ Prod.fst (fun p _ => p.2)
    (fun y => (measurable_pi_apply y).comp measurable_fst) (fun _ => measurable_snd) y

lemma path_m (y : J.verts) {t : ℝ} (ht : t ∈ Kick.span B) :
    Measurable fun p => j.path B L p y t :=
  L.pulse_flow_measurable (g:=fun p : Tape J => (drive B j.tree x j.marks p.1).force y)
    (j.current_m B y) (fun p => (drive B j.tree x j.marks p.1).integrable y)
    measurable_const measurable_const (fun _ => Kick.zero B) (fun _ => ht) (j.phase_m B L y)

lemma path_c (p : Tape J) (y : J.verts) :
    ContinuousOn (j.path B L p y) (Kick.span B) :=
  (L.flow (Kick.zero B) ((drive B j.tree x j.marks p.1).integrable y)).continuousOn _

lemma path_speed (y : J.verts) (R : ℝ) :
    MeasurableSet {p | ∀ t ∈ Kick.span B, ‖(j.path B L p y t).2‖ ≤ R} := by
  let f (t : Kick.span B) (p : Tape J) := ENNReal.ofReal (‖(j.path B L p y t).2‖ - R)
  have hf (t : Kick.span B) : Measurable (f t) :=
    ((j.path_m B L y t.property).snd.norm.sub measurable_const).ennreal_ofReal
  have hf' (p : Tape J) : Continuous (fun t => f t p) :=
    ENNReal.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp (j.path_c B L p y)).snd.norm.sub continuous_const)
  have h := measurable_iSup_of_lowerSemicontinuous hf (fun p => (hf' p).lowerSemicontinuous)
  have he : {p | ∀ t ∈ Kick.span B, ‖(j.path B L p y t).2‖ ≤ R} = {p | (⨆ t, f t) p ≤ 0} := by
    ext p
    simp only [mem_ofPred_eq,iSup_apply,iSup_le_iff,Subtype.forall,f]
    simp only [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero,sub_nonpos]
  rw [he]
  exact measurableSet_le h measurable_const

lemma global_m : MeasurableSet {p : Tape J | j.globalAt w B C L p.2 p.1} := by
  simp only [globalAt,roughGlobal,ofPred_forall,ofPred_and]
  refine MeasurableSet.iInter fun y => MeasurableSet.inter
    (((measurable_pi_apply y).comp measurable_fst) (proper_m ..)) ?_
  apply MeasurableSet.inter ((j.phase_m B L y) measurableSet_closedBall)
  simpa only [ofPred_forall,path,Kick.span] using j.path_speed B L y (budget w B C)


def door (R η : ℝ) (a b : J.verts) (p : Tape J) (t : ℝ) : Prop :=
  ∀ u v, roughOnHard (twig q J) j.tree x j.marks s(a,b) u v →
    Kick.speed n (p.1 v) * |t-(p.1 v).1| ≤ R *
      ‖(j.path B L p u (Board.cutTime B t)).1 - (j.path B L p v (Board.cutTime B t)).1‖ + η

lemma door_witness (R η : ℝ) (a b : J.verts) : RoughWitness (j.door B L R η a b) := by
  have c (p : Tape J) (v : J.verts) :
      Continuous (fun t => (j.path B L p v (Board.cutTime B t)).1) :=
    ((continuousOn_iff_continuous_domRestrict.mp
      (j.path_c B L p v)).comp continuous_projIcc).fst
  have m (t : ℝ) (v : J.verts) :
      Measurable (fun p => (j.path B L p v (Board.cutTime B t)).1) :=
    (j.path_m B L v (Set.projIcc _ _ ((Kick.zero B).1.trans (Kick.zero B).2) t).property).fst
  unfold door
  apply Board.joint_forall; intro u; apply Board.joint_forall; intro v
  by_cases h : roughOnHard (twig q J) j.tree x j.marks s(a,b) u v
  · simp only [h,true_implies]
    refine RoughWitness.le (fun t => ?_) (fun p => ?_) (fun t => ?_) (fun p => ?_)
    · have g : Measurable fun p : Tape J => p.1 v := (measurable_pi_apply v).comp measurable_fst
      exact ((speed_m n).comp g).mul (measurable_const.sub g.fst).abs
    · exact continuous_const.mul (continuous_id.sub continuous_const).abs
    · exact (measurable_const.mul ((m t u).sub (m t v)).norm).add measurable_const
    · exact (continuous_const.mul ((c p u).sub (c p v)).norm).add continuous_const
  simp only [h,false_implies]
  exact RoughWitness.static True

def gap (a b : J.verts) (p : Tape J) (t : ℝ) :=
  ‖(j.path B L p a t).1-(j.path B L p b t).1‖

lemma joint_m (a b : J.verts) (η : ℝ) {P : Tape J → ℝ → Prop} (h : RoughWitness P) :
    MeasurableSet {p | ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ η ∧ P p t} := by
  have sub : Icc 0 B.T ⊆ Kick.span B := Icc_subset_Icc_left (Kick.zero B).1
  have e := h.hit (gap:=j.gap B L a b) (η:=η) MeasurableSet.univ B.hT.le
    (fun t ht => ((j.path_m B L a (sub ht)).fst.sub (j.path_m B L b (sub ht)).fst).norm)
    (fun p => (((j.path_c B L p a).fst.sub (j.path_c B L p b).fst).norm.mono sub))
  simpa only [mem_univ,true_and] using e


def required (p : Tape J) (a b : J.verts) :=
  (∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ budget w B C*brush n) ∧
  (j.short a b →
    (∀ y, roughPathPin (twig q J) j.tree x s(a,b) y → ‖(p.1 y).2.1‖ ≤ budget w B C*brush n) ∧
    ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ budget w B C*brush n ∧
      j.door B L (budget w B C) (budget w B C*brush n) a b p t)

lemma required_m (a b : J.verts) :
    MeasurableSet {p : Tape J | j.required w B C L p a b} := by
  let R := budget w B C
  let η := R*brush n
  have gap₁ : MeasurableSet {p | ∃ t ∈ Icc 0 B.T, j.gap B L a b p t ≤ η} := by
    simpa only [and_true] using j.joint_m B L a b η (RoughWitness.static True)
  have gap₂ := j.joint_m B L a b η (j.door_witness B L R η a b)
  have m : MeasurableSet {p : Tape J | ∀ y, roughPathPin (twig q J) j.tree x s(a,b) y →
      ‖(p.1 y).2.1‖ ≤ η} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => ?_
    have u : Measurable fun p : Tape J => p.1 y := (measurable_pi_apply y).comp measurable_fst
    exact measurableSet_le u.snd.fst.norm measurable_const
  by_cases h : j.short a b
  · simp only [required,h,true_implies]
    exact gap₁.inter (m.inter gap₂)
  simp only [required,h,false_implies,and_true]
  exact gap₁

lemma together (p : Tape J) (g : j.globalAt w B C L p.2 p.1) (a b : J.verts) :
    j.contact w B C L p.2 p.1 a b ↔ j.required w B C L p a b := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,fun d => ?_⟩
    obtain ⟨_,_,_,u,t,ht,r,e⟩ := k d
    refine ⟨u,t,ht,r,?_⟩
    unfold door
    rw [Board.cut_eq B ht]
    exact e
  rintro ⟨h,k⟩
  refine ⟨h,fun d => ?_⟩
  obtain ⟨u,t,ht,r,e⟩ := k d
  unfold door at e
  rw [Board.cut_eq B ht] at e
  exact ⟨fun y _ => (g y).1,fun _ _ y _ => (g y).1,fun y _ => (g y).2.2,u,t,ht,r,e⟩

theorem joint : MeasurableSet {p : Tape J | p.1 ∈ j.event w B C L p.2} := by
  have e : {p : Tape J | p.1 ∈ j.event w B C L p.2} =
      {p : Tape J | j.globalAt w B C L p.2 p.1} ∩
      {p : Tape J | ∀ a b, j.ask a b → j.required w B C L p a b} := by
    ext p
    simp only [mem_inter_iff,event,mem_ofPred_eq]
    exact and_congr_right fun g => forall_congr' fun a => forall_congr' fun b =>
      imp_congr_right fun _ => j.together w B C L p g a b
  rw [e]
  refine (j.global_m w B C L).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    MeasurableSet.iInter fun _ => j.required_m w B C L a b

end Diagram

end
end CoulombR3.Section3.Specification
