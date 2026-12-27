import CoulombR3.Section3.ResidenceShell
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

lemma negative_span (x v : R3) (pp : 0 < p) (pq : 0 < q)
    (ref : q ≤ 2*(‖x‖+‖v‖)) (a : t ∈ Icc (-1:ℝ) 0) (a' : t' ∈ Icc (-1:ℝ) 0)
    (h : ‖x+t • v‖ ≤ p) (h' : ‖x+t' • v‖ ≤ p) : |t-t'| ≤ 10*p/q := by
  have c : |t-t'| ≤ 1 := abs_le.mpr (by constructor <;> linarith [a.1,a.2,a'.1,a'.2])
  have d : |t| ≤ 1 := abs_le.mpr ⟨a.1,a.2.trans zero_le_one⟩
  have rx : ‖x‖ ≤ p+‖v‖ := by
    have l := norm_sub_le (x+t • v) (t • v)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at l
    exact l.trans (add_le_add h (mul_le_of_le_one_left (norm_nonneg _) d))
  have u : |t-t'| * ‖v‖ ≤ 2*p := by
    rw [← Real.norm_eq_abs,←norm_smul,sub_smul,show t • v - t' • v = x+t • v - (x+t' • v) by abel]
    exact (norm_sub_le ..).trans ((add_le_add h h').trans_eq (two_mul _).symm)
  rw [le_div_iff₀ pq]
  linarith only [u,mul_le_of_le_one_left pp.le c,
    mul_le_mul_of_nonneg_left (show q ≤ 2*(p+‖v‖+‖v‖) by linarith) (abs_nonneg (t-t'))]

lemma negative_time (x v : R3) (pp : 0 < p) (pq : 0 < q) (h : q ≤ 2*(‖x‖+‖v‖)) :
    volume {t ∈ Icc (-1:ℝ) 0 | ‖x+t • v‖ ≤ p} ≤ ENNReal.ofReal (20*p/q) := by
  let S := {t ∈ Icc (-1:ℝ) 0 | ‖x+t • v‖ ≤ p}
  by_cases g : S.Nonempty
  · obtain ⟨s,m,v₁⟩ := g
    have sub : S ⊆ Icc (s-10*p/q) (s+10*p/q) := by
      rintro t ⟨a,b⟩
      have r := abs_le.mp (negative_span x v pp pq h a m b v₁)
      constructor <;> linarith
    exact (measure_mono sub).trans_eq (by rw [Real.volume_Icc];congr 1;ring)
  change volume S ≤ _
  rw [Set.not_nonempty_iff_eq_empty.mp g,measure_empty]
  exact bot_le

lemma actual_neg (P : GroupSystem n) (i j : Fin n) (ht : t ≤ 0) :
    (actual P i t).1 - (actual P j t).1 =
      P.x i 0 - P.x j 0 + t • P.vRel i j 0 := by
  simp only [actual,pin,max_eq_right ht,Restoration.castPin,min_eq_left ht,history,
    GroupSystem.vRel,smul_sub]
  abel

lemma actual_pos (P : GroupSystem n) (i : Fin n) (ht : 0 ≤ t) :
    actual P i t = history P t i := by
  simp [actual,pin,max_eq_left ht,Restoration.castPin,min_eq_right ht]

def equivalent (P : GroupSystem n) (i j : Fin n) :=
  P.qScale i j 0 ≤ 2 * (P.r i j 0 + ‖P.vRel i j 0‖)

lemma residence (B : ExtendedBackground) (h : Shell P C) (hc : 0 < C) (pn : i ≠ j)
    (pq : 0 < q) (lo : ∀ t ∈ Icc 0 P.t₁, q ≤ P.qScale i j t)
    (eq : equivalent P i j) (st : 0 ≤ P.t₁) (p : ℝ) (hp : 0 < p) :
    volume {t ∈ Icc (-B.Tbar) P.t₁ | ‖(actual P i t).1 - (actual P j t).1‖ ≤ p} ≤
      ENNReal.ofReal ((20+4*C)*p/q) := by
  have h₁ := negative_time (P.x i 0-P.x j 0) (P.vRel i j 0) hp pq
    ((lo _ ⟨le_rfl,st⟩).trans eq)
  have h₂ := positive_time h hc pn pq lo p hp
  rw [add_mul, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans (add_le_add h₁ h₂))
  rintro t ⟨⟨a,b⟩,l⟩
  rcases le_total t 0 with v|v
  · rw [actual_neg P _ _ v] at l
    exact .inl ⟨⟨(neg_le_neg (B.hTbar_le.trans B.hT_le_one)).trans a,v⟩,l⟩
  rw [actual_pos P _ v,actual_pos P _ v] at l
  exact .inr ⟨⟨v,b⟩,l⟩

end Residence

end
end CoulombR3.Section3.TwoChords
