import NewtonI.Spread.Smooth
import NewtonI.Spread.Real
import NewtonI.Seed.Clock

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


variable {i₀ : Fin A.n} {Y₀ : RoughLeg B.interval L.value 0}
def sep (P : Trial A) (i₀ : Fin A.n) (Y₀ : RoughLeg (B.interval) L.value 0) (t : ℝ) :=
  Coarse.vector Y₀ t - Coarse.phaseAt P i₀ t

lemma along_positive (e : P.P.s ≤ B.T)
    (v : ∀ t ∈ Icc 0 P.P.s, ‖Y₀.v t - P.P.V i₀ t‖ ≤ W)
    (hs : s ∈ Icc 0 P.P.s) (ht : t ∈ Icc 0 P.P.s) :
    ‖(Y₀.x t - P.P.X i₀ t) - (Y₀.x s - P.P.X i₀ s)‖ ≤ W*|t-s| := by
  have sub : Icc 0 P.P.s ⊆ B.interval :=
    Icc_subset_Icc (neg_nonpos.mpr B.early.le) e
  have u := (Y₀.continuous_v.mono ((uIcc_subset_Icc hs ht).trans sub)).intervalIntegrable (μ:=volume)
  have vx : ContinuousOn (P.P.V i₀) (Icc 0 P.P.s) := P.P.cV _
  have j := (vx.mono (uIcc_subset_Icc hs ht)).intervalIntegrable (μ:=volume)
  have dx : P.P.X i₀ t - P.P.X i₀ s = ∫ w in s..t, P.P.V i₀ w :=
    (Linear.segment_ftc (x:=P.P.X i₀)
      (fun w hw => (P.P.regular.dx (uIcc_subset_Icc hs ht hw) i₀).hasDerivWithinAt)
      (vx.mono (uIcc_subset_Icc hs ht))).symm
  rw [sub_sub_sub_comm,Y₀.x_equation _ (sub hs) _ (sub ht),
    dx,←intervalIntegral.integral_sub u j]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
    v r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr))

lemma sep_eq (e : P.P.s ≤ B.T) (a₁ : Coarse.Field A B L)
    (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    (sep P i₀ Y₀ t).1 = Y₀.x (pin t) - P.P.X i₀ (pin t) + min t 0 • (Y₀.v 0 - P.P.V i₀ 0) := by
  rw [sep,Coarse.Smooth.free_leg Y₀ a₁ (Icc_subset_Icc_right e ht),Coarse.phaseAt,←Kick.cast_sub]
  change (Y₀.x (pin t) - P.P.X i₀ (pin t)) + min t 0 • (Y₀.v (pin t) - P.P.V i₀ (pin t)) = _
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

lemma sliding (e : P.P.s ≤ B.T) (a₁ : Coarse.Field A B L)
    (b : ∀ t ∈ Icc (-B.Tbar) P.P.s, ‖sep P i₀ Y₀ t‖ ≤ W)
    (hs : s ∈ Icc (-B.Tbar) P.P.s) (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖(sep P i₀ Y₀ t).1 - (sep P i₀ Y₀ s).1‖ ≤ W*|t-s| := by
  have v (t) (ht : t ∈ Icc 0 P.P.s) : ‖Y₀.v t - P.P.V i₀ t‖ ≤ W := by
    have g := (norm_snd_le _).trans (b t ⟨(neg_nonpos.mpr B.early.le).trans ht.1,ht.2⟩)
    simpa only [sep,Coarse.phaseAt,pin,max_eq_left ht.1,Prod.snd_sub,Coarse.vector,castPin,Physical.Prefix.V] using g
  have j := along_positive e v (s:=pin s) (t:=pin t) ⟨le_max_right ..,max_le hs.2 P.P.origin⟩
    ⟨le_max_right ..,max_le ht.2 P.P.origin⟩
  rw [sep_eq e a₁ ht,sep_eq e a₁ hs,add_sub_add_comm,←sub_smul,←pin_split s t,mul_add]
  refine (norm_add_le ..).trans (add_le_add j ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (v 0 ⟨le_rfl,P.P.origin⟩) (abs_nonneg _)

end
end NewtonI.Spread
