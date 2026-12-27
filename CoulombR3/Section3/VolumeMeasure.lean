import CoulombR3.Section3.VolumeSlice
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
variable {v : Times q} {o : Orientation q} {r : Rows q x}
    {c : Scene H} {z₀ z₁ : Phases H.verts} {a₀ : State n} {s : ℝ}
    {l : Extra q x → Cell}

theorem cast_preserves (s : ℝ) : MeasurePreserving (castPin s) volume volume := by
  have mc : Measurable (castPin s) := by unfold castPin; fun_prop
  refine ⟨mc,?_⟩
  rw [Measure.volume_eq_prod]
  ext S hS
  rw [Measure.map_apply mc hS,Measure.prod_apply_symm (mc hS),Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro u
  have m : MeasurableSet ((fun a => (a,u)) ⁻¹' S) :=
    (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure R3) (min s 0 • u)).measure_preimage m.nullMeasurableSet

lemma neg_preserves : MeasurePreserving (Neg.neg : PhasePoint → PhasePoint) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg _).prod (Measure.measurePreserving_neg _)

def read (r : Rows q x) (y : Phases H.verts) : Phases (Ed q) × PhasePoint :=
  (fun e => y (r.row e),y x)

lemma read_preserves (r : Rows q x) :
    MeasurePreserving (read r) volume (volume.prod volume) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option (Ed q) => PhasePoint)
  have a : MeasurePreserving e.symm (volume.prod volume) volume :=
    ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  let j := MeasurableEquiv.piCongrLeft (fun _ => PhasePoint) r.index
  have b : MeasurePreserving j volume volume := measurePreserving_piCongrLeft (fun _ => volume) _
  have eq : read r = e ∘ j := by
    funext y
    have l (i) : j y i = y (r.index.symm i) := by
      obtain ⟨u,rfl⟩ := r.index.surjective i
      rw [r.index.symm_apply_apply]
      exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => PhasePoint) r.index y u
    symm
    refine Prod.ext (funext fun i => l (some i)) ?_
    change j y none = y x
    rw [l,← r.zero,r.index.symm_apply_apply]
  rw [eq]
  exact (a.symm e.symm).comp b

end
end CoulombR3.Section3.TreeVolume
