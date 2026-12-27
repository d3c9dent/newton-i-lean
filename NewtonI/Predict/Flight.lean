import NewtonI.Predict.Spin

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

variable {D₀ : System} {z z' : PhasePoint} {j : Aug}

structure Flight (m R T : ℝ) where
  x : ℝ → R3
  v : ℝ → R3
  dx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t
  dv : ∀ t ∈ Icc 0 T, HasDerivWithinAt v ((2*m) • core R (x t)) (Icc 0 T) t
  mass : 0 < m
  radius : 0 < R

namespace System
variable (P : System)

lemma translate (ha : a ∈ Icc 0 P.T) :
    MapsTo (fun t => t-a) (Icc 0 P.T) P.span := by
  intro t ht
  exact ⟨by linarith [ht.1,ha.2],by linarith [ht.2,ha.1]⟩

lemma derivatives (ha : a ∈ Icc 0 P.T) (hr : P.ρ ≤ R) (z : PhasePoint) (ht : t ∈ Icc 0 P.T) :
    HasDerivWithinAt (fun u => (P.eval (R,z) (u-a)).2)
      ((P.eval (R,z) (t-a)).2.2,(2*P.m) • core R (P.eval (R,z) (t-a)).2.1) (Icc 0 P.T) t := by
  have b := P.translate ha ht
  have h := (P.derivative (R,z) b).scomp t
    (((hasDerivAt_id' t).sub_const a).hasDerivWithinAt (s:=Icc 0 P.T)) (P.translate ha)
  rw [one_smul] at h
  have hh := (ContinuousLinearMap.snd ℝ ℝ PhasePoint).hasFDerivAt.comp_hasDerivWithinAt t h
  unfold field at hh
  rw [P.first (R,z) b, max_eq_left hr] at hh
  rw [P.eval_eq b]
  exact hh.congr (fun u hu => congrArg Prod.snd (P.eval_eq (P.translate ha hu) _))
    (congrArg Prod.snd (P.eval_eq b _))

def launch (ha : a ∈ Icc 0 P.T) (hr : P.ρ ≤ R) (z : PhasePoint) : Flight P.m R P.T where
  x t := (P.eval (R,z) (t-a)).2.1
  v t := (P.eval (R,z) (t-a)).2.2
  dx t ht := (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivWithinAt t
    (P.derivatives ha hr z ht)
  dv t ht := (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivWithinAt t
    (P.derivatives ha hr z ht)
  mass := P.mass
  radius := P.floor.trans_le hr

lemma start (ha : a ∈ Icc 0 P.T) (hr : P.ρ ≤ R) (z : PhasePoint) :
    (P.launch ha hr z).x a = z.1 ∧ (P.launch ha hr z).v a = z.2 := by
  simp [launch,P.eval_eq P.zero,P.initial]

end System
namespace Flight
variable (L : Flight m R T)

lemma cx : ContinuousOn L.x (Icc 0 T) := fun _ h => (L.dx _ h).continuousWithinAt
lemma cv : ContinuousOn L.v (Icc 0 T) := fun _ h => (L.dv _ h).continuousWithinAt
def kick (t : ℝ) := m • core R (L.x t)
lemma ck : ContinuousOn L.kick (Icc 0 T) := by
  have h : core R = Binary.cut R := funext (core_eq L.radius)
  unfold kick
  rw [h]
  exact (continuousOn_const (c:=m)).smul ((Binary.cut_cont L.radius).comp_continuousOn L.cx)
end Flight

end
end NewtonI.Predict

