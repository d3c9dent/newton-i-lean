import NewtonI.Early.Price

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}
open Descent Coordinates
def event (A : Cover.Family) (bg : Background) (h : 0 < err) (e : Edge A.n) :=
  realized fun R : Trial A => R.q = qChoice bg err h ∧ R.Stopped ∧ R.passing e ∧
    R.G.Q e ≤ R.N^(-(7:ℝ)/25) ∧ R.G.θ e = R.N^(df bg err)

def oneClass (A : Cover.Family) (bg : Background) (h : 0 < err) (e : Edge A.n) (q : ℝ) :=
  realized fun R : Trial A => R.q = qChoice bg err h ∧ R.Stopped ∧ R.passing e ∧
    R.G.Q e ≤ R.N^(-(7:ℝ)/25) ∧ R.G.θ e = R.N^(df bg err) ∧
    q/2 ≤ R.G.Q e ∧ R.G.Q e ≤ q

lemma class_bound (I : NewtonBackground) (e : Edge A.n) (hm : Matches bg A A.n)
    (pay : Paid bg err A.n) (hn : 1 ≤ (A.n:ℝ)) (h : 0 < err) (hq : 0 < q) :
    product I.seedLaw A.n (oneClass A bg h e q) ≤ cap I ^ 2 *
      ENNReal.ofReal (ticket bg * (A.n:ℝ)⁻¹^2 / (A.n:ℝ)^df bg err) := by
  let N := (A.n:ℝ)
  let d := N^df bg err
  let p := distance N⁻¹ q d
  let D := model A.D p
  let U := window N⁻¹ p q (W bg.L0) (boxSize bg)
  let K := freq bg N⁻¹ p
  let T := fun i : ℕ => ((i:ℝ)+1)/K
  let J := fun i => {x | T i ∈ Icc 0 D.B.T ∧ D.atTime (T i) (select e.l e.r x) ∈ U}
  have hd : 1 ≤ d := Real.one_le_rpow hn (df_pos bg h).le
  have a : 0 < N⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hn)
  have hp := distance_pos a hq (zero_lt_one.trans_le hd)
  have cov : ∀ x ∈ oneClass A bg h e q, ∃ i ∈ Finset.range ⌊K⌋₊, x ∈ J i := by
    rintro _ ⟨R,⟨c,s,passing,slow,eq,lo,hi⟩,rfl⟩
    have deep : R.deep e := ⟨passing,eq.symm ▸ hd⟩
    have l : p ≤ R.G.p e := (class_range a (R.G.pp e) (R.G.QQ e)
      (zero_lt_one.trans_le hd) (R.G.θ_eq e) lo hi
      ((half_le_self (zero_le_one.trans hd)).trans eq.ge) eq.le).1
    obtain ⟨i,mem,ht⟩ := grid_traverse s deep hm hp l
    exact ⟨i,mem,R.P.full (R.traverse_subset s deep ht),
      reach s deep hm c pay slow lo hi eq (by rw [eq]; rfl) ht⟩
  apply (union_price _ J (fun _ => cap I ^ 2 * volume U) cov
    (fun i _ => slice I D e (window_meas ..) (T i))).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_right (early_cost bg a hq hd rfl) _

lemma event_bound (I : NewtonBackground) (e : Edge A.n) (hm : Matches bg A A.n)
    (pay : Paid bg err A.n) (hn : 1 ≤ (A.n:ℝ)) (h : 0 < err) :
    product I.seedLaw A.n (event A bg h e) ≤
      (count (Real.log A.n) : ℝ≥0∞) * (cap I ^ 2 *
        ENNReal.ofReal (ticket bg * (A.n:ℝ)⁻¹^2 / (A.n:ℝ)^df bg err)) := by
  let U := fun i : ℕ => oneClass A bg h e ((1/2:ℝ)^i)
  have cov : ∀ x ∈ event A bg h e, ∃ i ∈ Finset.range (count (Real.log A.n)), x ∈ U i := by
    rintro _ ⟨R,⟨c,s,passing,slow,eq⟩,rfl⟩
    have hi : R.G.Q e ≤ 1 := slow.trans (Real.rpow_le_one_of_one_le_of_nonpos R.one (by norm_num))
    obtain ⟨i,l,r⟩ := exists_nat_pow_near_of_lt_one (R.G.QQ e) hi
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    refine ⟨i,in_count ?_,R,⟨c,s,passing,slow,eq,?_,r⟩,rfl⟩
    · have ll : R.N⁻¹ ≤ R.G.Q e := by
        rw [← Real.rpow_neg_one]
        exact (Real.rpow_le_rpow_of_exponent_le R.one (by norm_num : (-1:ℝ) ≤ -(1/3:ℝ))).trans
          (R.G.Q_lower e)
      have u := Real.log_le_log (inv_pos.mpr R.nn) (ll.trans r)
      rw [Real.log_inv,Real.log_pow,one_div,Real.log_inv] at u
      change (i:ℝ) * Real.log 2 ≤ Real.log R.N
      linarith only [u]
    rw [pow_succ] at l
    linarith only [l]
  apply (union_price _ U (fun _ => _) cov
    (fun i _ => class_bound I e hm pay hn h (by positivity : 0 < (1/2:ℝ)^i))).trans
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
end
end NewtonI.Early

