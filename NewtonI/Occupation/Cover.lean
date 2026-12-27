import NewtonI.Occupation.Proposition

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Occupation
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500

lemma cover {ι : Type*} (S : Finset ι) (J : ι → Set ℝ) {B : Set ℝ} {L C : ℝ}
    (h : B ⊆ ⋃ i ∈ S, J i) (hc : (S.card:ℝ) ≤ C)
    (hl : 0 ≤ L) (hj : ∀ i ∈ S, volume (J i) ≤ ENNReal.ofReal L) :
    volume B ≤ ENNReal.ofReal (C*L) := by
  apply (measure_mono h).trans
  apply (measure_biUnion_finset_le S J).trans
  apply (Finset.sum_le_sum hj).trans
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hl)

namespace Curve
variable {A : Cover.Family} {U₀ U t u p : ℝ} {K : ℕ} {X Y : Curve A U₀ K}

lemma monotone (X Y : Curve A U₀ K) (h : t ≤ u) : X.signature Y t ⊆ X.signature Y u :=
  fun _ hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,((Finset.mem_filter.mp hr).2).trans h⟩

lemma ordered (he : (X.signature Y t).card = (X.signature Y u).card) :
    X.signature Y t = X.signature Y u := by
  rcases le_total t u with h|h
  · exact Finset.eq_of_subset_of_card_le (X.monotone Y h) he.ge
  · exact (Finset.eq_of_subset_of_card_le (X.monotone Y h) he.le).symm

lemma regular_volume {B : Set ℝ} (hU : U₀ ≤ U) (hp : 0 ≤ p) (hs : B ⊆ X.dom Y)
    (ha : ∀ t ∈ B, X.away Y U t) (hr : ∀ t ∈ B, ‖X.y Y t‖ ≤ p)
    (hv : ∀ t ∈ B, U/6 ≤ ‖X.w Y t‖) :
    volume B ≤ ENNReal.ofReal ((2*(K:ℝ)+1)*(48*p/U)) := by
  let F (i : ℕ) := B ∩ {t | (X.signature Y t).card = i}
  have h₀ := X.positive.trans_le hU
  apply cover (Finset.range (2*K+1)) F _ _ (by positivity)
  · intro i _
    rcases (F i).eq_empty_or_nonempty with he|⟨t,ht⟩
    · rw [he,measure_empty]; exact bot_le
    exact bound_set hU (hs ht.1) (inter_subset_left.trans hs) (fun u hu =>
      same (ha t ht.1) (ha u hu.1) (ordered (Eq.trans ht.2 (Eq.symm hu.2))))
      (hr t ht.1) (fun u hu => hr _ hu.1) (hv t ht.1)
  · intro t ht
    have hh : (X.signature Y t).card ≤ 2*K := (Finset.card_filter_le _ _).trans (X.card Y)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le hh),ht,rfl⟩
  · rw [Finset.card_range]
    push_cast
    exact le_rfl

lemma deleted_volume {B : Set ℝ} (hw : 0 ≤ window A.n U K)
    (ha : ∀ t ∈ B, ¬ X.away Y U t) :
    volume B ≤ ENNReal.ofReal ((2*(K:ℝ))*(2*window A.n U K)) := by
  let F (r : ℝ) := Icc (r-window A.n U K) (r+window A.n U K)
  refine cover (X.cuts Y) F ?_ (by exact_mod_cast X.card Y) (by positivity) ?_
  · intro t ht
    have h := ha _ ht
    unfold away at h
    push Not at h
    obtain ⟨r,hr,h⟩ := h
    have he := abs_lt.mp h
    exact mem_iUnion₂.mpr ⟨r,hr,by change r - _ ≤ t; linarith,by change t ≤ r + _; linarith⟩
  · intro r _
    unfold F
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)

def fastCost (K : ℕ) := (2*(K:ℝ)+1)*48+4*K*C₂ K
lemma fastCost_nn (K : ℕ) : 0 ≤ fastCost K := by have := C₂_pos K; unfold fastCost; positivity

theorem fast {B : Set ℝ} (hn : 0 < (A.n:ℝ)) (hU : U₀ ≤ U) (hp : 0 ≤ p)
    (hs : B ⊆ X.dom Y) (hr : ∀ t ∈ B, ‖X.y Y t‖ ≤ p)
    (hv : ∀ t ∈ B, U/6 ≤ ‖X.w Y t‖) (hb : 1 ≤ A.n*U^2*p) :
    volume B ≤ ENNReal.ofReal (fastCost K*p/U) := by
  have h₀ := X.positive.trans_le hU
  have hw := window_pos hn h₀ K
  have h₁ := regular_volume (X:=X) (Y:=Y) (B:=B ∩ {t | X.away Y U t}) hU hp
    (inter_subset_left.trans hs) (fun _ h => h.2) (fun _ h => hr _ h.1) (fun _ h => hv _ h.1)
  have h₂ := deleted_volume (X:=X) (Y:=Y) (B:=B \ {t | X.away Y U t}) hw.le (fun _ h => h.2)
  have hd : window A.n U K ≤ C₂ K*p/U := by
    have hc := C₂_pos K
    rw [window]
    field_simp
    linarith
  rw [← inter_union_sdiff B {t | X.away Y U t}]
  apply (measure_union_le _ _).trans
  apply (add_le_add h₁ h₂).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold fastCost
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) K)]
end Curve

end
end NewtonI.Occupation
