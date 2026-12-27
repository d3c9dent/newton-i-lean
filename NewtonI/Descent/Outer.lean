import NewtonI.Descent.Sample
import NewtonI.Coordinates.Atlas

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}
open Timing SimpleGraph CoulombR3.Section3.Coordinates
open NewtonI.Coordinates
variable {S : Finset (Edge A.n)} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {Q D T : S → ℝ} {I : NewtonBackground}

def visited (ch : FixedChoice bg err h) (C₀ : ℝ) (S : Finset (Edge A.n))
    (Q D T : S → ℝ) (R : Trial A) :=
  ∃ a : PrefixOK R ch C₀, Visit R a.stop S Q D T

/-- Fixed time bound for the union over all admitting prefixes. No
measurable dependence of a witness on the initial point is assumed. -/
theorem visit_outer (I : NewtonBackground)
    (u : Tuned bg ch Mp C₀ A.n) (hm : Matches bg A A.n)
    (hd : 0 ≤ d) (window : SparseWindow bg d (pinParam bg 0).chi A.n)
    (sz : (S.card:ℝ) ≤ d * Real.log A.n) :
    product I.seedLaw A.n (realized (A:=A) (visited ch C₀ S Q D T)) ≤ cap I ^ (2*S.card) *
      (2 * ∏ e : S, volume (tile bg (A.n:ℝ)⁻¹ (Q e) (D e))) := by
  let f := visited (A:=A) ch C₀ S Q D T
  rcases (realized f).eq_empty_or_nonempty with z|⟨_,P,⟨p,v⟩,_⟩
  · rw [show realized (A:=A) (visited ch C₀ S Q D T) = ∅ from z,measure_empty]
    exact bot_le
  have s := visit_separate p.stop v
  let t := clocks s T
  let L := absolute t
  have pos : ∀ i, 0 ≤ t i := fun i => ((visit_descent s p v).inside i).1
  obtain ⟨sub,reg⟩ := coded_chart (H:=graph S) (ch:=ch) (C₀:=C₀) P.nn L f
    (fun _ w => w.choose) (by
      rintro R R' ⟨a,v⟩ ⟨b,w⟩ e
      have r := visit_descent s a v
      have y := visit_descent s b w
      refine ⟨r.fits y,compare_deep_labels r y u hm e hd window ?_⟩
      rw [edge_count,graph_size]; exact sz)
  let Z := fun e : S => tile bg (A.n:ℝ)⁻¹ (Q e) (D e)
  let F : State A.n → Phases (graph S).verts := fun x i => evolve (t i) x i
  have mz : MeasurableSet (Set.pi univ Z) :=
    MeasurableSet.pi Set.countable_univ (fun _ _ => target_meas ..)
  have mf : Measurable F := Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp (measurable_evolve P.P.size (pos i))
  let E := chartHull (H:=graph S) L bg f ∩ (readPairs S ∘ F) ⁻¹' Set.pi univ Z
  have mE : MeasurableSet E := (chartHull_meas _ _ _ P.nn).inter
    (((read_preserves s).measurable.comp mf) mz)
  have inc : realized f ⊆ E := by
    intro x hx
    refine ⟨sub hx,?_⟩
    obtain ⟨R,⟨a,rr⟩,eq⟩ := hx
    have eq' : R.P.x = fill x (takeIn (graph S).verts x) := by rw [eq,fill,sub_add_cancel]
    have h' := visit_hit s hm a.stop rr x _ eq'
    change readPairs S (F (fill x (takeIn (graph S).verts x))) ∈ Set.pi univ Z at h'
    rw [fill,sub_add_cancel] at h'
    exact h'
  refine (measure_mono inc).trans ?_
  rw [← vertex_count s]
  apply sample_chart I mE (fun b => Coordinates.observe b t)
    (fun b => fill b ⁻¹' chartHull (H:=graph S) L bg f)
  · intro b
    rw [observe_eq (H:=graph S) pos]
    exact reg b
  · exact fun _ _ e => e.1
  intro b
  rw [← volume_pi_pi Z,← (read_preserves s).measure_preimage mz.nullMeasurableSet]
  apply measure_mono
  rintro _ ⟨x,hx,rfl⟩
  exact hx.2
end
end NewtonI.Descent

