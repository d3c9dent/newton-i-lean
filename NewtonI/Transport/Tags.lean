import NewtonI.Transport.Truncation
import NewtonI.Transport.Empirical

/-! A bounded tag makes the lift one-to-one on labels, including
coinciding samples. -/
open Set Function MeasureTheory
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.Transport
open Concentration
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
variable {J n : ℕ} {R : ℝ} {x : Fin n → PhasePoint}
def tag (J : ℕ) (i : Fin n) := w J * i.val / n
def tagged (R : ℝ) (J : ℕ) (x : Fin n → PhasePoint) (i : Fin n) :=
  inject R J (tag J i) (x i)
lemma tag_small (J : ℕ) (i : Fin n) : |tag J i| ≤ w J := by
  have h₁ : 0 < n := i.pos
  have h₂ := w_pos J
  rw [tag,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) h₂.le)

lemma tagged_embedding (R : ℝ) (J : ℕ) (x : Fin n → PhasePoint) :
    MeasurableEmbedding (tagged R J x) := by
  refine ⟨?_,measurable_of_countable _,fun s _ => ((Set.toFinite s).image _).measurableSet⟩
  intro i j h
  have ht : tag J i = tag J j := congrArg (fun z : Space J => z.2.1) h
  have hp : 0 < n := i.pos
  have hq := w_pos J
  unfold tag at ht
  field_simp at ht
  exact Fin.ext (by exact_mod_cast ht)

lemma decoder (hn : 0 < n) (R : ℝ) (J : ℕ) (x : Fin n → PhasePoint) :
    ∃ d : Space J → Fin n, Measurable d ∧ LeftInverse d (tagged R J x) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he := tagged_embedding R J x
  exact ⟨he.invFun,he.measurable_invFun,he.leftInverse_invFun⟩

lemma tag_error (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R)
    {φ : Space J → ℝ} (hφ : LipschitzWith 1 φ) (i : Fin n) :
    |φ (tagged R J x i) - test R φ J (x i)| ≤ w J * R := by
  rw [← Real.dist_eq]
  apply (hφ.dist_le_mul _ _).trans
  rw [NNReal.coe_one,one_mul]
  exact residue hR (tag_small _ _) (hx i)

lemma tag_average (hn : 0 < n) (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R)
    {φ : Space J → ℝ} (hφ : LipschitzWith 1 φ) :
    |(∫ u, φ u ∂empirical hn (tagged R J x)) - avg (test R φ J) x| ≤ w J * R := by
  rw [empirical_avg hn _ hφ.continuous.measurable,avg,avg,← sub_div,← Finset.sum_sub_distrib,
    abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => tag_error hR hx hφ i)).trans_eq
  simp [mul_comm]

lemma inject_bounded {z : PhasePoint} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) (J : ℕ) {a : ℝ} (ha : |a| ≤ w J) :
    ‖inject R J a z‖ ≤ R := by
  rw [Prod.norm_def]
  refine max_le ((norm_fst_le (front R J J z)).trans ((draw_bound (J:=J) (code R J z)).trans hR)) ?_
  rw [Prod.norm_def]
  refine max_le ((ha.trans (w_le J)).trans hR) ?_
  change ‖w J • z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (w_pos J)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (w_le J)).trans hz

end
end NewtonI.Transport
