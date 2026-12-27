import NewtonI.Descent.Sample
import NewtonI.Descent.Bands

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}
open Timing SimpleGraph CoulombR3.Section3.Coordinates
open NewtonI.Coordinates
variable {S : Finset (Edge A.n)} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {Q D T : S → ℝ} {I : NewtonBackground}
open Finset

def wheels (bg : Background) (N C₀ : ℝ) (v : Band) : ℝ :=
  freq bg N⁻¹ (distance N⁻¹ (speed v) (depth C₀ v))
def tick (bg : Background) (N C₀ : ℝ) (v : Band) (i : ℕ) : ℝ :=
  ((i:ℝ)+1) / wheels bg N C₀ v

def span (r : ℝ) := 2*r+1

lemma count_le {x : ℝ} (h : 0 ≤ x) : (count x:ℝ) ≤ 2*x+1 := by
  unfold count
  push_cast
  exact add_le_add_left (Nat.floor_le (by positivity)) _

lemma extract {X : Type} [Fintype X] (p : X → ℝ) (r L : ℝ)
    (l : 1 ≤ L) (hr : 0 < r) (hp : ∀ i, 0 ≤ p i) (h : r*L ≤ ∑ i, p i) :
    ∃ S : Finset X, (S.card:ℝ) ≤ span r*L ∧ (∀ i ∈ S, 0 < p i) ∧
      r*L ≤ ∑ i ∈ S, max (Real.log 2) (p i) := by
  let U := univ.filter (fun i => 0 < p i)
  let k := count (r*L)
  have b : (k:ℝ) ≤ span r*L := by
    have ll := zero_lt_one.trans_le l
    unfold span
    linarith only [count_le (show 0 ≤ r*L by positivity),l,show k = count (r*L) from rfl]
  have hu : ∀ i ∈ U, 0 < p i := fun _ hi => (mem_filter.mp hi).2
  rcases le_total U.card k with u|u
  · refine ⟨U,le_trans (by exact_mod_cast u) b,hu,h.trans ?_⟩
    rw [← sum_subset (show U ⊆ univ from subset_univ _) (fun i _ hi =>
      le_antisymm (le_of_not_gt fun t => hi (mem_filter.mpr ⟨mem_univ _,t⟩)) (hp i))]
    exact sum_le_sum (fun _ _ => le_max_right _ _)
  obtain ⟨S,m,e⟩ := exists_subset_card_eq u
  refine ⟨S,e.symm ▸ b,fun _ hi => hu _ (m hi),?_⟩
  have ll := zero_lt_one.trans_le l
  have t : 2*(r*L) < (k:ℝ) := by
    unfold k count
    push_cast
    exact Nat.lt_floor_add_one _
  apply le_trans _ (sum_le_sum (s:=S) (fun i _ => le_max_left (Real.log 2) (p i)))
  rw [sum_const,nsmul_eq_mul,e]
  have mlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [t, mul_le_mul_of_nonneg_left mlog (Nat.cast_nonneg (α:=ℝ) k)]

lemma banded (a : PrefixOK R ch C₀) (s : Tuned bg ch Mp C₀ A.n) (hm : Matches bg A A.n)
    (he : 0 < R.penalty C₀ e) :
    ∃ v ∈ bands R.N (dg bg err),
      max (Real.log 2) (R.penalty C₀ e) ≤ 2*Real.log (tilt v) ∧
      R.N^(-R.q.c) ≤ R.G.Q e ∧ Class C₀ (R.G.Q e) (R.G.θ e) v ∧
      ∃ hd : R.deep e, ∃ i ∈ range ⌊wheels bg R.N C₀ v⌋₊,
        tick bg R.N C₀ v i ∈ R.traverse a.stop hd := by
  have high : R.N^(-R.q.c) ≤ R.G.Q e := by
    by_contra k
    simp [penalty,k] at he
  have cp : 0 < C₀ := by linarith only [s.cutoff]
  have hlog : 0 < Real.log (R.G.θ e / C₀) := by simpa [penalty,high] using he
  have eq : R.penalty C₀ e = Real.log (R.G.θ e/C₀) := by
    simp [penalty,high,max_eq_right hlog.le]
  have gt : C₀ < R.G.θ e :=
    (one_lt_div cp).mp ((Real.log_pos_iff (div_pos (R.G.θ_pos e) cp).le).mp hlog)
  have hc : R.q.c ≤ 1/10 := by rw [a.choice]; exact cf_tenth bg h
  have hd := R.high_passage a.stop (a.word a s hm).tl hc high (by linarith only [gt,s.cutoff])
  have lq : R.N⁻¹ ≤ R.G.Q e := by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le R.one (by linarith : (-1:ℝ) ≤ -R.q.c)).trans high
  have uq : R.G.Q e ≤ 1 := (R.arc_Q a.stop hd.1) ▸ (R.arc a.stop hd.1).Q_one
  have pl : R.penalty C₀ e ≤ dg bg err * Real.log R.N :=
    (single_le_sum (f:=R.penalty C₀) (fun i _ => R.penalty_nn _ i) (mem_univ e)).trans a.aggregate
  obtain ⟨v,bv,cv⟩ := find_band R.one s.cutoff lq uq gt (eq ▸ pl)
  refine ⟨v,bv,max_le (level_tilt v) (eq.symm ▸ gain s.cutoff v gt cv),high,cv,hd,?_⟩
  have pos := zero_lt_one.trans_le (depth_large s.cutoff v)
  have rng := class_range (inv_pos.mpr R.nn) (R.G.pp e) (R.G.QQ e) pos
    (R.G.θ_eq e) cv.1 cv.2.1 cv.2.2.1 cv.2.2.2
  exact grid_traverse a.stop hd hm (distance_pos (inv_pos.mpr R.nn) (speed_pos v) pos) rng.1

def sizes (bg : Background) (N C₀ : ℝ) {X : Type} [Fintype X] [DecidableEq X] (w : X → Band) :=
  Fintype.piFinset fun i => range ⌊wheels bg N C₀ (w i)⌋₊

def heavy (N r : ℝ) {X : Type} [Fintype X] (w : X → Band) :=
  N^(r/2) ≤ ∏ i, tilt (w i)

def times (bg : Background) (N C₀ : ℝ) {X : Type} (w : X → Band) (k : X → ℕ) :=
  fun i => tick bg N C₀ (w i) (k i)

theorem extract_visits (a : PrefixOK R ch C₀) (s : Tuned bg ch Mp C₀ A.n)
    (hm : Matches bg A A.n) (l : 1 ≤ Real.log R.N)
    (hpay : dg bg err * Real.log R.N ≤ ∑ e, R.penalty C₀ e) :
    ∃ S : Finset (Edge A.n), (S.card:ℝ) ≤ span (dg bg err) * Real.log R.N ∧
      ∃ w ∈ Fintype.piFinset (fun _ : S => bands R.N (dg bg err)), heavy R.N (dg bg err) w ∧
      ∃ k ∈ sizes bg R.N C₀ w, Visit R a.stop S (speed ∘ w) (depth C₀ ∘ w)
        (times bg R.N C₀ w k) := by
  obtain ⟨S,sz,act,pay⟩ := extract (R.penalty C₀) _ _ l (dg_pos bg h) (R.penalty_nn C₀) hpay
  choose w hw pen high cls pass using fun e : S => banded a s hm (act _ e.property)
  choose hd k hk inside using pass
  refine ⟨S,sz,w,Fintype.mem_piFinset.mpr hw,?_,k,Fintype.mem_piFinset.mpr hk,
    fun i => ⟨high i,(cls i).1,(cls i).2.1,(cls i).2.2.1,(cls i).2.2.2,hd i,inside i⟩⟩
  have u := sum_le_sum (s:=univ) (fun i _ => pen i)
  rw [← sum_attach] at pay
  have u' : dg bg err * Real.log R.N ≤ ∑ i : S, 2*Real.log (tilt (w i)) := pay.trans u
  rw [← mul_sum,← Real.log_prod (fun _ _ => (tilt_pos _).ne')] at u'
  unfold heavy
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos R.nn _)
    (prod_pos (fun i _ => tilt_pos (w i))),Real.log_rpow R.nn]
  linarith only [u']

end
end NewtonI.Descent

