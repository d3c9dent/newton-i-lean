import NewtonI.Anchor.Load

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {f : R3 → R3} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
def massFee (B : NewtonBackground) (U : Arc) := B.L0 + 48*(1728002*U.Q*U.A)
def momentFee (B : NewtonBackground) (D : ℝ) := B.L0 + 3*(16*(3456002*(1+Real.log D)))
def startFee (B : NewtonBackground) (W : ℝ) := B.L0 + 3*(16*(3456002*W+W*(1728002*W)))
def fast (B : NewtonBackground) (D W : ℝ) :=
  3*((1+startFee B W)*(1+startFee B W))*Real.exp (2*(2+momentFee B D+momentFee B D))
def slow (B : NewtonBackground) (D : ℝ) (U : Arc) :=
  multiplier (momentFee B D) * (1+massFee B U)

lemma centred (B : NewtonBackground) (a : s ∈ U.J₀) (b : t ∈ U.J₀)
    (h : U.θ ≤ D) (g : 144 ≤ D) : (load B a b).M (load B a b).c ≤ momentFee B D :=
  (load_bound B a b U.nearest).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Predict.fee_centre a b h g) (by norm_num)))

lemma Held.distance (h : Held B N Y s t Z₁ Z₂) (v : ∀ u ∈ uIcc s t, ‖delta Z₁ Z₂ u‖ ≤ M) :
    ‖gap Z₁ Z₂ t - gap Z₁ Z₂ s‖ ≤ M * |t-s| := by
  rw [h.dx _ left_mem_uIcc _ right_mem_uIcc]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => v u (uIoc_subset_uIcc hu)

lemma Held.first (h : Held B N Y s t Z₁ Z₂)
    (a : s ∈ U.J₀) (b : t ∈ U.J₀) (m : U.m = N⁻¹)
    (z : ∀ u ∈ uIcc s t, U.r u = ‖sep (Z₂ u)‖)
    (q : U.θ ≤ D) (g : 144 ≤ D) (y : 0 ≤ Y) :
    ∀ u ∈ uIcc s t, ‖delta Z₁ Z₂ u‖ ≤ slow B D U *
      (‖delta Z₁ Z₂ s‖+Y+‖gap Z₁ Z₂ s‖) := by
  let L := load B a b
  have hn := (L.M_nn _).trans (centred B a b q g)
  have l : Response s t L.f (gap Z₁ Z₂) (delta Z₁ Z₂) Y :=
    ⟨h.cv.intervalIntegrable,L.integrable.mono_set (by rw [uIcc_of_le min_le_max]; exact Subset.rfl),L.nn,h.dx,excess B N Z₁ Z₂,
      h.cf.intervalIntegrable,fun u hu => (h.lip _ hu).trans (mul_le_mul_of_nonneg_right
        (controls B a b m (z u hu)) (norm_nonneg _)), h.dv⟩
  have c : (∫ u in uIcc s t, |u-L.c| * L.f u) ≤ momentFee B D := by
    rw [show uIcc s t = Icc (min s t) (max s t) from rfl,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le min_le_max]
    exact centred B a b q g
  intro u hu
  refine ((l.response (unit b a) hn y c).2 u hu).trans ?_
  unfold slow
  have hp : 0 ≤ multiplier (momentFee B D) := by unfold multiplier; positivity
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (load_mass B a b)) hp

lemma Held.second (h : Held B N Y s t Z₁ Z₂)
    (a : s ∈ U.J₀) (b : t ∈ U.J₀) (m : U.m = N⁻¹)
    (z : ∀ u ∈ uIcc s t, U.r u = ‖sep (Z₂ u)‖)
    (q : U.θ ≤ D) (g : 144 ≤ D) (p : D ≤ W) (w : |s-U.τ| ≤ W*U.h)
    (y : 0 ≤ Y) (o : gap Z₁ Z₂ s = 0) :
    ‖delta Z₁ Z₂ t‖ ≤ fast B D W * (‖delta Z₁ Z₂ s‖+Y) := by
  let L := load B a b
  have k : Slow.Input s t (gap Z₁ Z₂) (delta Z₁ Z₂) (excess B N Z₁ Z₂)
      (‖delta Z₁ Z₂ s‖+Y) := by
    refine ⟨by positivity,h.cx,h.cv,h.cf,by rw [o,norm_zero];positivity,
      fun u hu => h.dx _ left_mem_uIcc _ hu,fun u hu => ?_⟩
    have j := h.dv u hu
    rw [sub_right_comm] at j
    exact (norm_le_norm_sub_add _ _).trans (by linarith only [j])
  have l : ∀ u ∈ uIcc s t, ‖excess B N Z₁ Z₂ u‖ ≤ (L.f u + L.f u) * ‖gap Z₁ Z₂ u‖ :=
    fun u hu => (h.lip _ hu).trans (mul_le_mul_of_nonneg_right
      ((controls B a b m (z u hu)).trans (le_add_of_nonneg_right (L.nn _ hu))) (norm_nonneg _))
  have g₀ : L.M s ≤ startFee B W := (load_bound B a b a).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Predict.fee_initial a b (q.trans p) (by linarith) w) (by norm_num)))
  have g₁ : L.M L.c ≤ momentFee B D := centred B a b q g
  refine le_trans (le_add_of_nonneg_right (integral_nonneg fun u => norm_nonneg _))
    ((Predict.one_centre L k o l).trans ?_)
  unfold fast
  rw [mul_right_comm _ _ (Real.exp _)]
  have := L.M_nn s
  have := this.trans g₀
  gcongr

end
end NewtonI.Anchor

