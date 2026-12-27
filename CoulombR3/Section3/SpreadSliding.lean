import CoulombR3.Section3.SpreadApply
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

variable {i₀ : Fin n} {Y₀ : RoughLeg (Kick.span B) L.value 0} {W₀ : ℝ}

def sep (P : GroupSystem n) (i₀ : Fin n) (Y₀ : RoughLeg (Kick.span B) L.value 0) (t : ℝ) :=
  Kick.path Y₀ t - actual P i₀ t

lemma along_positive (h : Physical P) (e : P.t₁ ≤ B.T)
    (v : ∀ t ∈ Icc 0 P.t₁, ‖Y₀.v t - P.v i₀ t‖ ≤ W)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖(Y₀.x t - P.x i₀ t) - (Y₀.x s - P.x i₀ s)‖ ≤ W*|t-s| := by
  have sub := to_span e
  have u := (Y₀.continuous_v.mono ((uIcc_subset_Icc hs ht).trans sub)).intervalIntegrable (μ:=volume)
  have vx : ContinuousOn (P.v i₀) (Icc 0 P.t₁) := by rw [←h.zero]; exact P.hv_cont _
  have j := (vx.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ:=volume)
  rw [sub_sub_sub_comm,Y₀.x_equation _ (sub hs) _ (sub ht),
    P.hx_int i₀ s (h.zero.symm ▸ hs) t (h.zero.symm ▸ ht),←intervalIntegral.integral_sub u j]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
    v r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr))

lemma sep_eq (e : P.t₁ ≤ B.T) (a₁ : Kick.Field B L)
    (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    (sep P i₀ Y₀ t).1 = Y₀.x (pin t) - P.x i₀ (pin t) + min t 0 • (Y₀.v 0 - P.v i₀ 0) := by
  rw [sep,VelocityTest.free_leg Y₀ a₁ (Icc_subset_Icc_right e ht),actual,←cast_sub]
  change (Y₀.x (pin t) - P.x i₀ (pin t)) + min t 0 • (Y₀.v (pin t) - P.v i₀ (pin t)) = _
  rcases le_total t 0 with g|g
  · rw [pin,max_eq_right g]
  simp [min_eq_right g]

lemma pin_split (s t : ℝ) : |pin t - pin s| + |min t 0 - min s 0| = |t-s| := by
  unfold pin
  rcases le_total t 0 with a₁|a₁ <;> rcases le_total s 0 with b₁|b₁
  · simp [max_eq_right a₁,max_eq_right b₁,min_eq_left a₁,min_eq_left b₁]
  · rw [max_eq_right a₁,max_eq_left b₁,min_eq_left a₁,min_eq_right b₁,
      abs_of_nonpos (by linarith : 0-s ≤ 0),abs_of_nonpos (by linarith : t-0 ≤ 0),
      abs_of_nonpos (by linarith : t-s ≤ 0)]
    ring
  · rw [max_eq_left a₁,max_eq_right b₁,min_eq_right a₁,min_eq_left b₁,
      abs_of_nonneg (by linarith : 0 ≤ t-0),abs_of_nonneg (by linarith : 0 ≤ 0-s),
      abs_of_nonneg (by linarith : 0 ≤ t-s)]
    ring
  simp [max_eq_left a₁,max_eq_left b₁,min_eq_right a₁,min_eq_right b₁]

lemma sliding (h : Physical P) (e : P.t₁ ≤ B.T) (a₁ : Kick.Field B L)
    (b : ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖sep P i₀ Y₀ t‖ ≤ W)
    (hs : s ∈ Icc (-B.Tbar) P.t₁) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖(sep P i₀ Y₀ t).1 - (sep P i₀ Y₀ s).1‖ ≤ W*|t-s| := by
  have v (t) (ht : t ∈ Icc 0 P.t₁) : ‖Y₀.v t - P.v i₀ t‖ ≤ W := by
    have g := (norm_snd_le _).trans (b t ⟨(neg_nonpos.mpr B.hTbar.le).trans ht.1,ht.2⟩)
    simpa only [sep,actual,pin,max_eq_left ht.1,Prod.snd_sub,Kick.path,castPin,history] using g
  have j := along_positive h e v (s:=pin s) (t:=pin t) ⟨le_max_right ..,max_le hs.2 h.nn⟩
    ⟨le_max_right ..,max_le ht.2 h.nn⟩
  rw [sep_eq e a₁ ht,sep_eq e a₁ hs,add_sub_add_comm,←sub_smul,←pin_split s t,mul_add]
  refine (norm_add_le ..).trans (add_le_add j ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (v 0 ⟨le_rfl,h.nn⟩) (abs_nonneg _)

end
end CoulombR3.Section3.Spread
