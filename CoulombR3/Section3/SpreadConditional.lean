import CoulombR3.Section3.SpreadMatch
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

def tick (a : Route r H) (v : TreeVolume.Times a.q) (w : a.J.verts × a.J.verts)
    (x : Rest (label a.q) → ℝ) := stitch a.q (v,x) (side a w)

def timeCharge (a : Route r H) (B : ExtendedBackground) (A : ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (w : a.J.verts × a.J.verts) (t : ℝ) :=
  (clocks B A hn hc (side a w) univ)⁻¹ *
    TreeVolume.density B A (fun _ => P.t₁) (code a w.1) (code a w.2) (history P 0,t)

lemma timeCharge_m : Measurable (timeCharge a B A hn hc pair) :=
  measurable_const.mul ((TreeVolume.density_meas (by exact_mod_cast (show 0 < n by omega))
    B A (τ:=fun _ => P.t₁) measurable_const _ _).comp
      (measurable_const.prodMk measurable_id))

include vc
lemma conditional (r₁ : loose a pair) :
    probability (clocks B A hn hc (side a pair)) = volume.withDensity (timeCharge a B A hn hc pair) := by
  let e := side a pair
  let l := labels hn hc e
  let d (t : ℝ) := TreeVolume.density B A (fun _ => P.t₁)
    (code a pair.1) (code a pair.2) (history P 0,t)
  have md : Measurable d :=
    (TreeVolume.density_meas (by exact_mod_cast (show 0 < n by omega))
      B A (τ:=fun _ => P.t₁) measurable_const _ _).comp
        (measurable_const.prodMk measurable_id)
  change _ = volume.withDensity ((clocks B A hn hc e univ)⁻¹ • d)
  rw [withDensity_smul _ md]
  unfold probability
  congr 1
  have t : P.t₁ ≤ B.T := (prefix_info vc.1.phys.first).2.2.2
  have k₀ := time_measure (physical vc.1.phys.first) (t.trans B.hT_le_one) B A
    (τ:=fun _ => P.t₁) rfl (code a pair.1) (code a pair.2)
  refine Eq.trans ?_ k₀.symm
  have ne : ¬ e.IsDiag := by rw [Sym2.mk_isDiag_iff];exact r₁.ne
  have e' : s(l.left,l.right) = s(code a pair.1,code a pair.2) := labels_spec hn hc e ne
  change P.pulseWeightMeasure l.left l.right B.T B.Tbar A = _
  rcases Sym2.eq_iff.mp e' with ⟨h,g⟩|⟨h,g⟩
  · rw [h,g]
  rw [h,g,mass_swap]

theorem omitted_law (ap : 0 < A) (v : TreeVolume.Times a.q)
    {T : Set (Pins.Times n)} {test : a.J.verts × a.J.verts → ℝ → ℝ≥0∞}
    (m : ∀ w, Measurable (test w)) (pay : ∀ t ∈ T, project a.q t = v →
      ∃ w, loose a w ∧ (timeCharge a B A hn hc w (t (side a w)) ≤ test w (t (side a w)) ∨
         1 ≤ ∫⁻ u, test w u)) :
    omittedIntegral a.q (clocks B A hn hc) T v ≤ ∑ w, ∫⁻ u, test w u := by
  have fin := clocks_finite vc.1
  let μ := clocks B A hn hc
  let ν := fun j : Rest (label a.q) => Pins.along H μ j.val
  have pn (j : Rest (label a.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,μ,Pins.along,z] using clocks_pos vc.1 ap j.val
    simp [ν,Pins.along,z]
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  have f₃ : IsProbabilityMeasure (probabilities a.q μ) := by
    change IsProbabilityMeasure (Measure.pi fun j => probability (ν j)); infer_instance
  refine omitted_sum (keep:=loose a) (time:=tick a v)
    (density:=timeCharge a B A hn hc) m (prob_le_one (μ:=probabilities a.q μ)) ?_
    (fun _ _ => timeCharge_m) ?_ (fun x g => pay _ g (project_stitch _ _ _))
  · intro w h
    exact (measurable_pi_apply _).comp ((stitch_meas a.q).comp
      (measurable_const.prodMk measurable_id))
  intro w h
  let j : Rest (label a.q) := ⟨side a w,h.out⟩
  have e : tick a v w = Function.eval j := by
    funext x
    unfold tick stitch
    rw [dite_eq_right h.out]
  rw [e,←conditional vc h]
  refine (measurePreserving_eval (fun j => probability (ν j)) j).map_eq.trans ?_
  simp [ν,j,Pins.along,h.mem,μ]

end
end CoulombR3.Section3.Spread
