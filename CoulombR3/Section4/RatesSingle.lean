import CoulombR3.Section4.RatesEdge
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

open SimpleGraph Stop
variable {f : Sym2 (Fin n) → LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {v : Sym2 (Fin n) → ℝ} {u : Fin n → Fin n → ℝ}
    {M L N : ℝ} {m : ℕ} {w : Sym2 (Fin n) → Fin m → ℝ}

lemma single_sum (F : Finset (Sym2 (Fin n))) (W : Stamp n m → ℝ)
    (pos : ∀ X, 0 ≤ W X) :
    (∑ y : Pair n × Fin m, W (Pair.stamp y.1 y.2)) ≤ rankSum F W 0 + rankSum F W 1 := by
  let j := fun y : Pair n × Fin m => Pair.stamp y.1 y.2
  let Y := Finset.univ.image j
  let f (x : Stamp n m) := (if stampedRank F x.1 = 0 then W x else 0) +
    (if stampedRank F x.1 = 1 then W x else 0)
  have e (x : Stamp n m) (hx : x ∈ Y) : W x = f x := by
    obtain ⟨⟨p,i⟩,_,rfl⟩ := Finset.mem_image.mp hx
    have z := p.rank F i
    change W (p.stamp i) = f (p.stamp i)
    rcases Nat.eq_zero_or_pos (stampedRank F (p.stamp i).1) with t|t
    · simp [f,t]
    simp [f,show stampedRank F (p.stamp i).1 = 1 by omega]
  have u : (∑ y : Pair n × Fin m, W (Pair.stamp y.1 y.2)) = ∑ x ∈ Y, W x :=
    (Finset.sum_image (f:=W) (g:=j) Pair.stamped_inj.injOn).symm
  rw [u,Finset.sum_congr rfl e,rankSum,rankSum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y) ?_
  intro x _ _
  split <;> split <;> linarith [pos x]

/-- The single-edge graph has no variation cost. Each of its time stamps
is counted in exactly one of the first two rank sums. -/
theorem singleton_mass (D Z L : ℝ) (F : Finset (Sym2 (Fin n))) (mp : 0 < M)
    (l : ∀ e, 0 ≤ v e) (pos : ∀ e i, 0 ≤ w e i) (hs : ∀ e, ∑ i, w e i = v e) :
    let W := weightP (G:=(⊤ : SimpleGraph (Fin n))) M D Z L v w
    (∑ p : Pair n, v (Pair.name p)) ≤ Real.exp (1/(D^2*L)) * (rankSum F W 0 + rankSum F W 1) := by
  intro W
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_sum F W
    (weightP_nonneg _ _ _ _ _ _ pos)) (Real.exp_nonneg _))
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
  rw [←hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (p.bill i D Z L mp l w).symm

lemma twice_pairs (u : Fin n → Fin n → ℝ) (sym : ∀ i j, u i j = u j i) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, u i j) =
      2 * ∑ p : Pair n, u p.val.1 p.val.2 := by
  let f (x : Fin n × Fin n) := if x.1 < x.2 then u x.1 x.2 else 0
  have h : (∑ p : Pair n, u p.val.1 p.val.2) = ∑ x, f x := by
    unfold f
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (p:=fun x : Fin n × Fin n => x.1 < x.2)
      (fun x => by simp) (fun x => u x.1 x.2)).symm
  rw [h,two_mul]
  conv_rhs => rhs;rw [←Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) f]
  rw [← Finset.sum_add_distrib,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) by ext;simp,Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with w|w|w
  · simp [f,w,not_lt.mpr w.le,w.ne.symm]
  · subst j;simp [f]
  simp [f,w,not_lt.mpr w.le,w.ne,sym j i]

def row (P : GroupSystem n) (B : ExtendedBackground) (A : ℝ) (i : Fin n) :=
  ∑ j ∈ Finset.univ.erase i, bulkWeight P B.T A i j

def edgeConst (D : ℝ) := 4 * Real.exp (1/D^2)

lemma edge_cost (tr : Track B A P) (pr : Prepared r B A D Z M₀ hn hc)
    (dp : 0 < D) (lg : 1 ≤ Real.log n) :
    (∑ i, row P B A i) ≤ edgeConst D * (n:ℝ)^(1+r.δ) := by
  have a := tr.stamp_data (labels hn hc)
  have u := singleton_mass D Z (Real.log n) (Pins.actualF (labels hn hc) r.ν)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le tr.old) r.ζ)
    (tr.total_nonneg (labels hn hc)) a.1 a.2
  let z := mass r B A D Z (labels hn hc)
  have b (j : ℕ) (h : j ≤ 1) : z j ≤ (n:ℝ)^(1+r.δ) := by
    have v : 100 ≤ r.R := (rank_range29 r.hk r.hd (r.hd'.trans r.hu)).2.1
    refine (pr.bound j (by omega)).trans (Real.rpow_le_rpow_of_exponent_le tr.old ?_)
    have anti : StrictAnti (rankThreshold r.K r.δ) := strictAnti_nat_of_succ_lt
      fun x => sub_pos.mp (rank_step29 r.hk r.hd (r.hd'.trans r.hu) x).1
    exact (anti.antitone (Nat.zero_le j)).trans_eq (by simp [rankThreshold])
  have exp : Real.exp (1/(D^2*Real.log n)) ≤ Real.exp (1/D^2) :=
    Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right
      (sq_nonneg _) lg))
  unfold row
  rw [twice_pairs _ (bulkWeight_symm _ _ _)]
  have id (p : Pair n) : bulkWeight P B.T A p.val.1 p.val.2 =
      Section3.total B A (labels hn hc) (Pair.name p) := reads_total B A hn hc _ _ p.property.ne
  simp_rw [id]
  refine le_trans (mul_le_mul_of_nonneg_left (u.trans
    (mul_le_mul_of_nonneg_left (add_le_add (b 0 (by decide)) (b 1 le_rfl)) (Real.exp_nonneg _)))
    (by norm_num)) ?_
  unfold edgeConst
  nlinarith only [mul_le_mul_of_nonneg_right exp (Real.rpow_nonneg
    (Nat.cast_nonneg (α:=ℝ) n) (1+r.δ))]

end
end CoulombR3.Section4.Rates
