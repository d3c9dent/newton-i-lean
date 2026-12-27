import NewtonI.Predict.Scales

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical RealInnerProductSpace
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Predict
open Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 85000
variable {m ρ R S T a b c d s t u v w k r q p N X Y Z D W M : ℝ} {x y : R3}

open Physical Physical.Trial Physical.Prefix Weights
open scoped Interval
open CoulombR3.Section3.TreeVolume (pre)
variable {A : Cover.Family} {P Q : Trial A} {e : Edge A.n} {bg : Background} {err : ℝ}
  {he : 0 < err} {z : RoughPin}

def frozen (N T df : ℝ) (hn : 0 < N) (ht : 0 < T) : System :=
  ⟨N⁻¹,N⁻¹ / (N^df)^2,T,inv_pos.mpr hn,by positivity,ht⟩
abbrev model (P : Trial A) := frozen P.N A.T P.q.df P.nn A.D.B.hT
abbrev token (P : Trial A) (e : Edge A.n) (t : ℝ) : RoughPin := (t, Restore.segment P e.l e.r t)
abbrev run (P : Trial A) (e : Edge A.n) (t : ℝ) := (model P).shot (token P e t)
abbrev qK (P : Trial A) (e : Edge A.n) (t : ℝ) := (model P).speed (token P e t)
abbrev guess (P : Trial A) (e : Edge A.n) (t : ℝ) := (model P).force (token P e t)

lemma start_pos (P : Trial A) (e : Edge A.n) (t : ℝ) :
    (pre (token P e t)).2.1 = P.P.y e.l e.r (max t 0) := by
  rw [token,Restore.segment,CoulombR3.Section3.TreeVolume.pre_cast]
  rfl

namespace Hard
variable (L : Hard P bg e t)
include L
lemma anchor_time : (model P).anchor (token P e t) = max t 0 :=
  (model P).anchor_eq (show t ≤ A.T from (le_max_left ..).trans (P.P.full L.anchor).2)
lemma start : (run P e t).x (max t 0) = P.P.y e.l e.r (max t 0) ∧
    (run P e t).v (max t 0) = P.P.v e.l e.r (max t 0) := by
  have h := (model P).starts (token P e t)
  rw [L.anchor_time,start_pos] at h
  exact h

lemma energy :
    P.G.Q e^2/30 ≤ (model P).energy (token P e t) ∧
    (model P).energy (token P e t) ≤ (2*A.M*P.G.Q e)^2 := by
  have v := (P.arc L.stop L.passing).trueH
    (by rw [P.arc_Q]; exact L.short) L.anchor
  rw [P.arc_Q] at v
  rw [System.energy,start_pos]
  unfold Passage.Arc.v at v
  change _ ≤ Pair.energy P.N⁻¹ (P.P.y e.l e.r (max t 0))
      (P.P.u e.l e.r (max t 0)+P.P.g e.l e.r (max t 0)) ∧
    Pair.energy P.N⁻¹ (P.P.y e.l e.r (max t 0))
      (P.P.u e.l e.r (max t 0)+P.P.g e.l e.r (max t 0)) ≤ (2*A.M*P.G.Q e)^2 at v
  rw [P.P.ug] at v
  exact v
lemma positive : 0 < (model P).energy (token P e t) :=
  lt_of_lt_of_le (by have := P.G.QQ e; positivity) L.energy.1
lemma compare : P.G.Q e / 6 ≤ qK P e t ∧ qK P e t ≤ 2*A.M*P.G.Q e := by
  have ho := (P.arc L.stop L.passing).Q_one
  rw [P.arc_Q] at ho
  have hq := P.G.QQ e
  rw [qK,System.speed,if_pos L.positive]
  refine ⟨le_min (by linarith only [ho]) (Real.le_sqrt_of_sq_le ?_),
    (min_le_right _ _).trans (Real.sqrt_le_iff.mpr ⟨by have := A.mass; positivity,L.energy.2⟩)⟩
  nlinarith only [sq_nonneg (P.G.Q e),L.energy.1]
lemma stop_small : (model P).stop (token P e t) ≤ P.G.p e/4 := by
  have hn := P.nn
  have hd := L.toBudget.dp
  have hp := P.G.pp e
  have hq := P.G.QQ e
  have hk : 0 < qK P e t := (model P).speed_pos _
  have z : P.N⁻¹ = P.G.θ e * (P.G.p e * P.G.Q e ^ 2) := by
    unfold Local.Edges.θ
    change _ = (P.N * P.G.p e * P.G.Q e ^ 2)⁻¹ * _
    field_simp
  change P.N⁻¹/(depth P)^2/(qK P e t)^2 ≤ _
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity),z]
  calc
    _ ≤ depth P * (P.G.p e * P.G.Q e^2) :=
      mul_le_mul_of_nonneg_right L.theta (by positivity)
    _ = P.G.p e / 4 * (P.G.Q e/6)^2 * (144*depth P) := by ring
    _ ≤ _ := by
      have hb : 144*depth P ≤ (depth P)^2 := by nlinarith only [L.low]
      have hc := L.compare.1
      gcongr

lemma min_radius (hu : u ∈ P.P.J) : P.G.p e ≤ ‖P.P.y e.l e.r u‖ :=
  P.G.minimal e _ hu
lemma launch : (model P).Launch (token P e t) := by
  refine ⟨L.positive,?_⟩
  rw [start_pos]
  exact L.stop_small.trans ((div_le_self (P.G.pp e).le (by norm_num)).trans (L.min_radius L.anchor))
end Hard

end
end NewtonI.Predict
