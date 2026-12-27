-- Adapted from CoulombR3/Section3/LagMotion.lean for the attractive comparison field.
import NewtonI.Coarse.Blend
import CoulombR3.Section3.LagCircuit
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Lag
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section3.Lag TreeVolume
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

def gain (B : Coarse.Kit) (L : RoughSpatialField) :=
  Real.exp (max 1 L.lip * (B.T - -B.Tbar))

theorem gain_one (B : Coarse.Kit) (L : RoughSpatialField) : 1 ≤ gain B L :=
  Real.one_le_exp (mul_nonneg ((zero_le_one' ℝ).trans (le_max_left _ _))
    (sub_nonneg.mpr ((B.zero).1.trans (B.zero).2)))

theorem gain_pos (B : Coarse.Kit) (L : RoughSpatialField) : 0 < gain B L := Real.exp_pos _

theorem forward (L : RoughSpatialField) {s : ℝ} (hs : s ∈ B.interval) (ht : t ∈ B.interval)
    {f : ℝ → R3} (hf : IntegrableOn f (B.interval)) (z z' : PhasePoint) :
    ‖(L.flow hs hf).atPhase z t - (L.flow hs hf).atPhase z' t‖ ≤ gain B L * ‖z-z'‖ :=
  (L.flow_uniform_lip hs ht hf).norm_sub_le z z'

theorem backward (L : RoughSpatialField) {s : ℝ} (hs : s ∈ B.interval) (ht : t ∈ B.interval)
    {f : ℝ → R3} (hf : IntegrableOn f (B.interval)) (z z' : PhasePoint) :
    ‖z-z'‖ ≤ gain B L * ‖(L.flow hs hf).atPhase z t - (L.flow hs hf).atPhase z' t‖ := by
  simpa only [L.flow_restart hs ht hs,(L.flow hs hf).initial hs] using
    forward (B:=B) L ht hs hf ((L.flow hs hf).atPhase z t) ((L.flow hs hf).atPhase z' t)

def move (B : Coarse.Kit) (L : RoughSpatialField) (t : ℝ) (z : PhasePoint) :=
  (L.flow (B.zero) (g:=fun _ => 0) integrableOn_zero).atPhase z (Coarse.rootTime B t)

lemma move_m (B : Coarse.Kit) (L : RoughSpatialField) :
    Measurable (uncurry (move B L)) := by
  refine L.pulse_flow_measurable (g:=fun _ _ => 0) measurable_const
    (fun _ => integrableOn_zero) measurable_const ?_ (fun _ => B.zero)
    (fun p => (Coarse.rootTime B p.1).property) measurable_snd
  exact (continuous_subtypeVal.comp continuous_projIcc).measurable.comp measurable_fst

lemma move_at (ht : t ∈ B.interval) (Z : PhasePoint) :
    move B L t Z =
    (L.flow (B.zero) (g:=fun _ => 0) integrableOn_zero).atPhase Z t := by
  unfold move Coarse.rootTime
  rw [projIcc_of_mem _ ht]

lemma move_mp (data : RoughFieldData B.Tbar B.T) (t : ℝ) :
    MeasurePreserving (move B data.field t) volume volume := by
  apply data.field.flow_measurePreserving (B.zero) (Coarse.rootTime B t).property
    (g:=fun _ => 0) integrableOn_zero
  intro s _ z u v
  by_cases h : s ∈ Icc 0 B.T
  · simpa [RoughFieldData.field,RoughFieldData.extend,h] using data.sym s h z u v
  simp [RoughFieldData.field,RoughFieldData.extend,h]

lemma push_bound (B : Coarse.Kit) (L : RoughSpatialField) (t : ℝ) (Z Z' : PhasePoint) :
    ‖move B L t Z - move B L t Z'‖ ≤ gain B L * ‖Z-Z'‖ :=
  forward (B:=B) L (B.zero) (Coarse.rootTime B t).property (f:=fun _ => 0) integrableOn_zero _ _

lemma pull_bound (B : Coarse.Kit) (L : RoughSpatialField) (t : ℝ) (Z Z' : PhasePoint) :
    ‖Z-Z'‖ ≤ gain B L * ‖move B L t Z - move B L t Z'‖ :=
  backward (B:=B) L (B.zero) (Coarse.rootTime B t).property (f:=fun _ => 0) integrableOn_zero _ _

lemma move_inj (B : Coarse.Kit) (L : RoughSpatialField) (t : ℝ) :
    Injective (move B L t) := by
  intro z u h
  have l := pull_bound B L t z u
  rw [h,sub_self,norm_zero,mul_zero] at l
  exact sub_eq_zero.mp (norm_le_zero_iff.mp l)

lemma shift_mp (W : PhasePoint) : MeasurePreserving (fun z => z - W) volume volume :=
  (measurePreserving_sub_right (volume : Measure R3) W.1).prod
    (measurePreserving_sub_right (volume : Measure R3) W.2)

def diff (B : Coarse.Kit) (L : RoughSpatialField) (F : V → V) (τ : V → ℝ)
    (P : V → PhasePoint) (i : V) :=
  move B L (τ i) (P i) - move B L (τ i) (P (F i))

lemma diff_mp (data : RoughFieldData B.Tbar B.T) (h : Branches F s) (τ : V → ℝ) :
    MeasurePreserving (patch (diff B data.field F τ) s) volume volume ∧
    Injective (patch (diff B data.field F τ) s) := by
  have ne (i : V) (hi : i ∈ s) : F i ≠ i := by
    obtain ⟨j,m,h⟩ := h {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty _)
    obtain rfl := Finset.mem_singleton.mp m
    simpa using h
  apply triangular (μ:=fun _ => volume) _ h
  · intro i _ p q a b; rw [diff,diff,a,b]
  · intro i hi p
    simp only [diff,update_self,update_of_ne (ne i hi)]
    exact (shift_mp (move B data.field (τ i) (p (F i)))).comp
      (move_mp data (τ i))
  · intro i hi p q e u
    unfold diff at u
    rw [e] at u
    exact move_inj _ _ _ (sub_left_inj.mp u)
  apply Measurable.of_eval
  intro i
  exact ((move_mp data _).measurable.comp (measurable_pi_apply i)).sub
    ((move_mp data _).measurable.comp (measurable_pi_apply _))

end
end NewtonI.Lag


