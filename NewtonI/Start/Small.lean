import NewtonI.Start.Regular
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartSmall.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


open Reduction
variable {b σ ζ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}

def Q (N : ℝ) (z : Pt) := FreePin.q N ‖z.1‖ ‖z.2‖
lemma Q_neg (N : ℝ) (z : Pt) : Q N (-z) = Q N z := by simp [Q]
def scale (N : ℝ) (x : V → Pt) := pairs (Q N) (Q_neg N) x
def special (N ν : ℝ) (x : V → Pt) :=
  (⊤ : SimpleGraph V).edgeFinset.filter (fun e => scale N x e ≤ N^(-1/3+ν))

lemma floor_scale (hn : 1 ≤ N) (hr : 0 < r) (hu : 0 ≤ u) :
    N^(-(1/3:ℝ)) ≤ FreePin.q N r u := by
  have np : 0 < N := by linarith
  have a : N^(-(1/3:ℝ)) ≤ (1:ℝ) := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  let v := (Real.sqrt (N*r))⁻¹
  have vp : 0 < v := by unfold v; positivity
  have e : (N^(-(1/3:ℝ)))^3 = r * v^2 := by
    rw [←Real.rpow_mul_natCast np.le]
    unfold v
    rw [inv_pow,Real.sq_sqrt (by positivity)]
    norm_num [Real.rpow_neg_one]
    field_simp
  refine le_min a ?_
  change N^(-(1/3:ℝ)) ≤ r+u+v
  by_contra! h
  have q := pow_lt_pow_left₀ h (by positivity : 0 ≤ r+u+v) (by decide : 3 ≠ 0)
  rw [e] at q
  refine q.not_ge ?_
  rw [show (r+u+v)^3 = (r+u+v)*(r+u+v)^2 by ring]
  gcongr <;> linarith

lemma scale_small {ν : ℝ} (hn : 1 < N) (hv : ν ≤ 1/100)
    (h : FreePin.q N r u ≤ N^(-1/3+ν)) (_hr : 0 < r) (hu : 0 ≤ u) :
    r ≤ N^(-1/3+ν) := by
  have lt : N^(-1/3+ν) < (1:ℝ) := Real.rpow_lt_one_of_one_lt_of_neg hn (by linarith)
  have t := min_le_iff.mp h
  exact le_trans (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N*r))] :
    r ≤ r + u + (Real.sqrt (N*r))⁻¹) (t.resolve_left lt.not_ge)

lemma small_numerical {ν : ℝ} (hn : 1 < N) (hv : ν ≤ 1/100) (ha : 0 < A)
    (l : A*Real.log N ≤ N^(1/20:ℝ))
    (hr : 0 < r) (hu : 0 ≤ u) (h : FreePin.q N r u ≤ N^(-1/3+ν)) :
    level N heavy ≤ (A * r^2 * FreePin.q N r u ^ 2)⁻¹ := by
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  have rp := scale_small hn hv h hr hu
  have qp := (Real.rpow_pos_of_pos np _).trans_le (floor_scale hn.le hr hu)
  rw [← one_div,le_div_iff₀ (by positivity)]
  calc
    _ = (A*Real.log N) * N^(1+heavy) * r^2 * FreePin.q N r u ^ 2 := by
      rw [level,Real.rpow_add np,Real.rpow_one]; ring
    _ ≤ N^(1/20:ℝ) * N^(1+heavy) * (N^(-1/3+ν))^2 * (N^(-1/3+ν))^2 := by gcongr
    _ ≤ 1 := by
      rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_add np]
      apply Real.rpow_le_one_of_one_le_of_nonpos hn.le
      unfold heavy; push_cast; linarith

lemma special_heavy {ν : ℝ} (hn : 1 < N) (hv : ν ≤ 1/100) (ha : 0 < A)
    (l : A*Real.log N ≤ N^(1/20:ℝ)) (r : Regular F x) :
    ∀ e ∈ special N ν x, N^heavy ≤ W F N A x e := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨a,d⟩ := Finset.mem_filter.mp he
    have ne : i ≠ j := (show (⊤ : SimpleGraph V).Adj i j from SimpleGraph.mem_edgeFinset.mp a).ne
    have t : 0 < ‖(x i).1 - (x j).1‖ := norm_sub_pos_iff.mpr (r.2.ne ne)
    rw [W,pairs_eq,weight_iff hn,energy,indicator_of_mem (difference (r.1 i) (r.1 j))]
    exact small_numerical hn hv ha l t (norm_nonneg _) d

end
end NewtonI.Start
