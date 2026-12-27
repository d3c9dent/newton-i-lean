import NewtonI.Weights.Enhance
import CoulombR3.Section2.LocalAngular

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Weights
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2

open LocalEdge

def bins (N : ℝ) := ⌈Real.logb 2 N⌉₊+1
def dyad := LocalEdge.dyadicScale

lemma dyad_pos (j : ℕ) : 0 < dyad j := by unfold dyad LocalEdge.dyadicScale; positivity
lemma dyad_one (j : ℕ) : dyad j ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

namespace Pulse
variable (P : Pulse)

def clip (x : ℝ) := min P.s (max x 0)
def shell (j : ℕ) := {x | dyad j/2 < P.q (P.clip x) ∧ P.q (P.clip x) ≤ dyad j}

lemma clip_mem (x : ℝ) : P.clip x ∈ P.J :=
  ⟨le_min P.origin (le_max_right ..),min_le_left ..⟩

lemma clip_eq {x : ℝ} (hx : x ∈ P.J) : P.clip x = x := by
  rw [clip,max_eq_left hx.1,min_eq_right hx.2]

lemma meas_shell (j : ℕ) : MeasurableSet (P.shell j) := by
  have h : Continuous (fun x => P.q (P.clip x)) :=
    P.cq.comp_continuous (show Continuous P.clip by unfold clip; fun_prop) P.clip_mem
  exact (measurableSet_lt measurable_const h.measurable).inter
    (measurableSet_le h.measurable measurable_const)

lemma shell_scale {j : ℕ} {x : ℝ} (hx : x ∈ P.shell j) (hs : x ≤ P.s) :
    dyad j/2 < P.qHat x ∧ P.qHat x ≤ dyad j := by
  unfold shell clip at hx
  rw [mem_ofPred_eq,min_eq_right (max_le hs P.origin)] at hx
  exact hx

lemma scale_in_shell {j : ℕ} {x : ℝ} (hx : x ∈ P.J) :
    x ∈ P.shell j ↔ dyad j/2 < P.q x ∧ P.q x ≤ dyad j := by
  simp only [shell,mem_ofPred_eq,P.clip_eq hx]

lemma exists_bin {q : ℝ} (hl : P.S ≤ q) (hu : q ≤ 1) :
    ∃ j ∈ Finset.range (bins P.N), dyad j/2 < q ∧ q ≤ dyad j := by
  have hq := P.SS.trans_le hl
  have hinv : P.N⁻¹ ≤ q := by
    rw [← Real.rpow_neg_one]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith [P.sample] : 1 ≤ P.N) (show (-1:ℝ) ≤ -(1:ℝ)/3 by norm_num)) hl
  obtain ⟨j,hj,hj',hlog⟩ := exists_dyadic_shell hq hu
  have he := (inv_anti₀ (inv_pos.mpr P.nn) hinv).trans_eq (inv_inv _)
  have hd := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (inv_pos.mpr hq) he
  have h : j ≤ ⌈Real.logb 2 P.N⌉₊ := by exact_mod_cast (hlog.trans (hd.trans (Nat.le_ceil _)))
  exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le h),
    by simpa only [dyad,LocalEdge.dyadicScale,pow_succ,mul_inv,div_eq_mul_inv] using hj,hj'⟩

lemma cover : (⋃ j ∈ Finset.range (bins P.N), P.shell j) = univ := by
  apply eq_univ_of_forall
  intro t
  obtain ⟨j,hj,h⟩ := P.exists_bin (P.scale_lower _ (P.clip_mem t)) (P.scale_upper _ (P.clip_mem t))
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,h⟩⟩

lemma sum_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {A : ℝ}
    (ha : ∀ j, μ.real (P.shell j) ≤ A) :
    μ.real univ ≤ (bins P.N:ℝ) * A := by
  rw [← P.cover]
  exact (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun j _ => ha j).trans_eq (by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]))

lemma negative_shell {j : ℕ} (hl : dyad j/2 < P.Q) (hu : P.Q ≤ dyad j) :
    Icc (-P.d) 0 ⊆ P.shell j := by
  intro t ht
  unfold shell clip
  rw [mem_ofPred_eq,max_eq_right ht.2,min_eq_right P.origin]
  exact ⟨hl,hu⟩

end Pulse

namespace Extra
variable {P : Pulse} (E : Extra P)

abbrev mass (j : ℕ) := E.ω.μ.real (P.shell j)
abbrev dmass (P : Pulse) (j : ℕ) := P.dStar.μ.real (P.shell j)

lemma shell_dom (j : ℕ) : dmass P j ≤ P.Z*dyad j * E.mass j :=
  E.dStar_bound (P.meas_shell j) (dyad_pos j).le fun _ hx => (P.shell_scale hx.1 hx.2.2).2

lemma initial_shell {j : ℕ} (hl : dyad j/2 < P.Q) (hu : P.Q ≤ dyad j) :
    P.start/P.Z ≤ E.mass j := by
  let := P.raw.finite
  exact ((P.raw.negative P.dd).symm.le.trans
    (measureReal_mono (P.negative_shell hl hu))).trans E.apply_lower

lemma shell_positive {j : ℕ} (h : 0 < E.mass j ∨ 0 < dmass P j) :
    0 < E.mass j := by
  rcases h with h|h
  · exact h
  · exact pos_of_mul_pos_right (h.trans_le (E.shell_dom j)) (mul_pos P.ZZ (dyad_pos j)).le
end Extra

end
end NewtonI.Weights
