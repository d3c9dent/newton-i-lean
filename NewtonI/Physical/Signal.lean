import NewtonI.Physical.Prefix
import NewtonI.Binary.Matching

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

lemma cq (h : i ≠ j) : ContinuousOn (P.qAt i j) P.J := by
  have hi : ContinuousOn (fun t => ((A.n:ℝ) * ‖P.y i j t‖)⁻¹) P.J :=
    (continuousOn_const.mul (P.cy i j).norm).inv₀ fun _ ht => (mul_pos P.nn (P.rr h ht)).ne'
  exact continuousOn_const.inf (((P.cy i j).norm.add (P.cv i j).norm).add hi.sqrt)

def pulse (h : i ≠ j) : Pulse where
  n := A.n
  T := A.T
  s := P.s
  a := P.a.a
  A₀ := P.a.A₀
  r := P.r i j
  q := P.qAt i j
  sample := P.sample
  time := A.D.B.hT
  origin := P.origin
  duration := P.duration
  back := P.a.back
  cost := P.a.cost
  cost_one := P.a.one
  cr := (P.cy i j).norm
  cq := P.cq h
  rad _ ht := P.rr h ht
  scale_lower _ ht := scale_le_q P.size (P.rr h ht) _
  scale_upper _ _ := q_le_one _ _ _

lemma pulseQ (h : i ≠ j) : (P.pulse h).Q = speedScale P.x i j := by
  change speedScale (P.z 0) i j = _
  rw [P.regular.initial]
lemma small (h : i ≠ j) : binary A.b P.x i j ↔ (P.pulse h).Q ≤ A.S*A.b := by
  rw [P.pulseQ,Cover.Family.S,A.scale]; rfl
lemma pulse_symm (h : i ≠ j) : P.pulse h = P.pulse h.symm := by
  have er : P.r i j = P.r j i := funext fun t => norm_sub_rev (P.X i t) (P.X j t)
  have eq : P.qAt i j = P.qAt j i := by
    funext t
    change min 1 (P.r i j t + ‖P.V i t - P.V j t‖ + Real.sqrt (((A.n:ℝ)*P.r i j t)⁻¹)) =
      min 1 (P.r j i t + ‖P.V j t - P.V i t‖ + Real.sqrt (((A.n:ℝ)*P.r j i t)⁻¹))
    rw [er,norm_sub_rev]
  unfold pulse
  congr 1

lemma minimum (i j : Fin A.n) : ∃ t ∈ P.J, ∀ u ∈ P.J, P.r i j t ≤ P.r i j u :=
  isCompact_Icc.exists_isMinOn ⟨0,P.zero⟩ (P.cy i j).norm
/-- Least minimizer of the radius, fixing ties before observing the prefix. -/
def τ (i j : Fin A.n) :=
  sInf {t ∈ P.J | ∀ u ∈ P.J, P.r i j t ≤ P.r i j u}

lemma first_nearest (i j : Fin A.n) :
    IsLeast {t ∈ P.J | ∀ u ∈ P.J, P.r i j t ≤ P.r i j u} (P.τ i j) := by
  obtain ⟨v,hv,lv⟩ := P.minimum i j
  have eq : {t ∈ P.J | ∀ u ∈ P.J, P.r i j t ≤ P.r i j u} =
      {t ∈ P.J | P.r i j t ≤ P.r i j v} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2 v hv⟩,fun h => ⟨h.1,fun _ g => h.2.trans (lv _ g)⟩⟩
  unfold τ
  rw [eq]
  exact (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (P.cy i j).norm continuousOn_const)
    (fun _ h => h.1)).isLeast_sInf ⟨v,hv,le_rfl⟩

lemma nearest (i j : Fin A.n) : P.τ i j ∈ P.J := (P.first_nearest i j).1.1
lemma minimal (i j : Fin A.n) : ∀ u ∈ P.J, P.r i j (P.τ i j) ≤ P.r i j u :=
  (P.first_nearest i j).1.2

/-- Input to §2 on a regular sample after the initial exclusions. -/
structure Initial : Prop where
  compact : ∀ i, ‖P.x i‖ ≤ A.M
  start : P.x ∈ Pair.start A.n A.b
  matching : P.x ∈ Particles.matching A.n A.b
  valid : ∀ i j, i ≠ j → binary A.b P.x i j → Binary.select i j P.x ∈ A.valid

lemma bounds (hp : P.Initial) (i j : Fin A.n) :
    ‖P.y i j 0‖ ≤ 2*A.M ∧ ‖P.u i j 0‖ ≤ 2*A.M := by
  rw [P.y_zero,P.u_zero]
  have h : ‖P.x i - P.x j‖ ≤ 2*A.M := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hp.compact i) (hp.compact j))
  exact ⟨(norm_fst_le (P.x i-P.x j)).trans h,(norm_snd_le (P.x i-P.x j)).trans h⟩

open Passage

def I (i j : Fin A.n) := total P.s (A.n:ℝ)⁻¹ (P.y i j)
lemma I_symm (i j : Fin A.n) : P.I i j = P.I j i := by
  have h : impulseDensity (A.n:ℝ)⁻¹ (P.y i j) = impulseDensity (A.n:ℝ)⁻¹ (P.y j i) := by
    funext a
    unfold impulseDensity
    rw [show ‖P.y i j a‖ = ‖P.y j i a‖ from norm_sub_rev (P.X i a) (P.X j a)]
  unfold I total
  rw [h]

end Prefix

end
end NewtonI.Physical

