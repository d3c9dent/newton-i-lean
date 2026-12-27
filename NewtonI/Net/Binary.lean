import NewtonI.Net.Scale

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

namespace Point
open Binary Tube
variable {A : Cover.Family} {n p : ℕ} {β u t b L E H M C : ℝ} {x y : Point A}

open NewtonI.Cover

abbrev Word := Six × Six
def word (A : Cover.Family) (z : Two) : Word :=
  (labels A.M (mesh A.n) ((A.arc z).cen 0),labels A.b (mesh A.n) ((A.arc z).rel 0))
def words (A : Cover.Family) := boxes A.M (mesh A.n) ×ˢ boxes A.b (mesh A.n)
variable {z w : Two}
lemma word_mem (a : Ready A β) (hz : z ∈ A.valid) : word A z ∈ words A :=
  Finset.mem_product.mpr ⟨labels_mem a.mesh_pos (A.cen_bound hz),labels_mem a.mesh_pos (A.rel_bound hz)⟩
lemma word_gap (a : Ready A β) (hz : z ∈ A.valid) (hw : w ∈ A.valid)
    (he : word A z = word A w) : (A.arc z).gap (A.arc w) 0 ≤ mesh A.n := by
  rw [History.gap_eq]
  exact (max_le (labels_gap a.mesh_pos (A.rel_bound hz) (A.rel_bound hw) (congrArg Prod.snd he))
    (labels_gap a.mesh_pos (A.cen_bound hz) (A.cen_bound hw) (congrArg Prod.fst he))).trans
    (half_le_self a.mesh_pos.le)

lemma box_count (a : Size β H M b p n) {D : ℝ} (hd : 1 ≤ D) (h : D ≤ n) :
    ((boxes D (mesh n)).card:ℝ) ≤ (n:ℝ)^48 := by
  have hh := (boxes_bound hd a.mesh_pos a.mesh_one)
  have he : 17 ≤ (n:ℝ)^3 := le_trans (by norm_num : (17:ℝ) ≤ 3^3)
    (pow_le_pow_left₀ (by norm_num) a.sample _)
  apply hh.trans
  rw [mesh,div_inv_eq_mul]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul he h (zero_le_one.trans hd) (by positivity)) (pow_nonneg (Nat.cast_nonneg _) 4)) 6).trans_eq
  ring

def records (A : Cover.Family) := (Finset.univ : Finset (Fin 2)) ×ˢ words A
lemma records_count (a : Ready A β) : ((records A).card:ℝ) ≤ (A.n:ℝ)^97 := by
  rw [records,words,Finset.card_product,Finset.card_product,Finset.card_univ,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul (show 2 ≤ (A.n:ℝ) by linarith [a.sample])
    (mul_le_mul (box_count a A.mass a.support) (box_count a A.b1 a.bound) (by positivity)
      (by positivity)) (by positivity) (Nat.cast_nonneg _)).trans_eq
  ring

lemma trace_close (a : Ready A β) (hβ : 0 < β) (hb : β ≤ 1/10)
    (hz : z ∈ A.valid) (hw : w ∈ A.valid) (he : word A z = word A w)
    (ht : t ∈ A.I) (l : Fin 2) :
    ‖A.D.trace z t l-A.D.trace w t l‖ ≤ 2*tolerance A.n β := by
  have h₀ := word_gap a hz hw he
  have h₁ := A.certificate.single hw (A.arc_solves hz A.D.zero ht) (by
    rw [zero_div,add_zero]; exact h₀.trans (mesh_fit a hb)) t right_mem_uIcc
  rw [zero_div,add_zero] at h₁
  have h₂ := h₁.trans ((mul_le_mul_of_nonneg_left h₀ (pow_pos A.bp _).le).trans (mesh_budget a hβ))
  apply (split_phase A.D.hs _ _ l).trans
  change (A.arc z).cenGap (A.arc w) t + A.S/2*(A.arc z).relGap (A.arc w) t ≤ _
  have hc := ((A.arc z).cen_le (A.arc w) t).trans h₂
  have hr := ((A.arc z).rel_le (A.arc w) t).trans h₂
  have hs : A.S ≤ 1 := A.scale.le.trans (Trial.scale_one A)
  rw [two_mul]
  exact add_le_add hc ((mul_le_of_le_one_left ((A.arc z).rel_nn (A.arc w) t)
    (by linarith : A.S/2 ≤ 1)).trans hr)

end Point

end
end NewtonI.Net
