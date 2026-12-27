import NewtonI.Anchor.Limit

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
variable {Z₀ : ℝ → Pair}

lemma timed (a : s ∈ U.J₀) (b : t ∈ U.J₀) (w : |s-U.τ| ≤ W*U.h)
    (hp : 0 ≤ W) : U.Q*|t-s| ≤ (121+W)*U.r t := by
  have v := U.QQ
  have n : U.p ≤ U.r t := U.minimal t b
  have l := U.radial_comparable b
  have f := mul_le_mul_of_nonneg_left w v.le
  rw [show U.Q*(W*U.h) = W*U.p by unfold Arc.h;field_simp] at f
  rw [abs_sub_comm s] at f
  linarith only [l.1,U.pp,f,mul_le_mul_of_nonneg_left n hp,
    mul_le_mul_of_nonneg_left (abs_sub_le t U.τ s) v.le]

def ordinaryFee (B : NewtonBackground) (D W : ℝ) := 1 + fast B D W * (2+B.L0)

lemma Encounter.ordinary (h : Encounter B N ρ D E U Z₀)
    (a : s ∈ U.J₀) (start : ‖x-Z₀ s‖ ≤ E) (eq : sep x = sep (Z₀ s))
    (p : D ≤ W) (w : |s-U.τ| ≤ W*U.h)
    (room : 4 * (ordinaryFee B D W * E) * (121+W) < U.Q) :
    ∀ t ∈ U.J₀, ‖run B N ρ s x t-Z₀ t‖ ≤ ordinaryFee B D W * E ∧
      ρ ≤ ‖sep (run B N ρ s x t)‖ := by
  let z := x.1.1-(Z₀ s).1.1
  let V := run B N ρ s x
  let Z := fun t => slide z (Z₀ t)
  let M := fast B D W * (2+B.L0)*E
  have hp : 0 ≤ W := by linarith [h.high]
  have l : ‖z‖ ≤ E := (norm_fst_le (x-Z₀ s).1).trans ((norm_fst_le _).trans start)
  have eq' : pos x = pos (Z s) := same_slide eq
  have i : V s = x := begin_at (Icc_subset_Icc_right h.true.fit a) N ρ x
  have b : gap V Z s = 0 := by rw [gap,i,eq',sub_self]
  have j := h.shift z
  have d : ‖delta V Z s‖ ≤ E := by
    rw [delta,i]
    exact (speed_dist x (Z₀ s)).trans start
  have k : 0 ≤ fast B D W := by unfold fast startFee; positivity [B.hL0]
  have me : 0 ≤ M := by unfold M; positivity [h.pe,B.hL0]
  have paid : ordinaryFee B D W*E = M+E := by unfold ordinaryFee M;ring
  have m : 4*M*(121+W) < U.Q := by
    rw [paid] at room
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.pe) (by norm_num)) (by positivity)) room
  have local_bound (t) (ht : t ∈ U.J₀) (r : Held B N (E+B.L0*‖z‖) s t V Z) :
      4 * ‖gap V Z t‖ < U.r t ∧ ‖V t-Z t‖ ≤ M := by
    have e (u) (hu : u ∈ uIcc s t) : ‖delta V Z u‖ ≤ M := by
      have sub := uIcc_subset_uIcc (show s ∈ uIcc s t from left_mem_uIcc) hu
      have r' : Held B N (E+B.L0*‖z‖) s u V Z :=
        ⟨r.cx.mono sub,r.cv.mono sub,r.cf.mono sub,fun _ i _ j => r.dx _ (sub i) _ (sub j),
          fun _ i => r.dv _ (sub i),fun _ i => r.lip _ (sub i)⟩
      refine (r'.second a (uIcc_subset_Icc a ht hu) j.mass
        (fun v q => j.rad v (uIcc_subset_Icc a ht (sub q))) j.theta j.high p w j.pe b).trans ?_
      unfold M
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [d,mul_le_mul_of_nonneg_left l B.hL0]) k
    have f := r.distance e
    rw [b,sub_zero] at f
    refine ⟨?_,dist_bound (f.trans (mul_le_of_le_one_right me (unit ht a))) (e _ right_mem_uIcc)⟩
    apply (mul_lt_mul_iff_right₀ U.QQ).mp
    calc
      _ ≤ 4*M*(U.Q*|t-s|) := by
        rw [show 4*M*(U.Q*|t-s|) = U.Q*(4*(M*|t-s|)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f (by norm_num)) U.QQ.le
      _ ≤ 4*M*((121+W)*U.r t) := mul_le_mul_of_nonneg_left (timed a ht w hp) (by positivity)
      _ < U.Q*U.r t := by rw [←mul_assoc];exact mul_lt_mul_of_pos_right m (U.rr ht)
  have start' : 4*‖pos x-pos (Z s)‖ < U.r s := by simpa only [eq',sub_self,norm_zero,mul_zero] using U.rr a
  intro t ht
  obtain ⟨g,r⟩ := j.limit a start' local_bound t ht
  rw [paid]
  have i := dist_triangle (V t) (Z t) (Z₀ t)
  simp only [dist_eq_norm] at i
  exact ⟨i.trans (add_le_add g ((slide_dist (Z₀ t) z).trans l)),r⟩

end
end NewtonI.Anchor

