import NewtonI.Net.Sparse

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

/-- A group with labels chosen on the longer physical history.
The index sets of retained forces are frozen on restriction to [0,u]. -/
structure Selection (A : Cover.Family) (k : ℕ) where
  R : Trial A
  label : Fin k ↪ Fin A.n
  keep : Fin k → Fin k → Bool

namespace Selection
variable {A : Cover.Family} {k : ℕ} (D : Selection A k) {u t : ℝ}
abbrev P := D.R.P
abbrev X (i : Fin k) := D.P.X (D.label i)
abbrev V (i : Fin k) := D.P.V (D.label i)
def links (i : Fin k) := Finset.univ.filter (fun j => D.keep i j = true ∧ i ≠ j)
def within (i : Fin k) := (D.links i).map D.label

def rhs (i : Fin k) (t : ℝ) :=
  (∑ j ∈ D.links i, D.P.force (D.label i) (D.label j) t) + D.P.E (D.label i) t

def U (i : Fin k) (t : ℝ) := (D.P.x (D.label i)).2 + ∫ v in (0:ℝ)..t, D.rhs i v
def g (i : Fin k) (t : ℝ) := D.V i t - D.U i t
lemma U_zero (i : Fin k) : D.U i 0 = (D.P.x (D.label i)).2 := by simp [U]
lemma g_zero (i : Fin k) : D.g i 0 = 0 := by rw [g,D.U_zero,V,Prefix.V,D.P.regular.initial,sub_self]

lemma rhs_cont (i : Fin k) : ContinuousOn (D.rhs i) D.P.J :=
  (continuousOn_finsetSum (D.links i) (fun j _ => D.P.cforce (D.label i) (D.label j))).add
    (D.P.cE _)

lemma U_diff (i : Fin k) (ht : t ∈ D.P.J) (hu : u ∈ D.P.J) :
    D.U i u - D.U i t = ∫ v in t..u, D.rhs i v := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (((D.rhs_cont i).mono (uIcc_subset_Icc D.P.zero ht)).intervalIntegrable)
    (((D.rhs_cont i).mono (uIcc_subset_Icc ht hu)).intervalIntegrable)
  unfold U
  rw [← h]
  abel

lemma X_diff (i : Fin k) (ht : t ∈ D.P.J) (hu : u ∈ D.P.J) :
    D.X i u - D.X i t = ∫ v in t..u, D.V i v := by
  have hc : ContinuousOn (D.V i) D.P.J := D.P.cV _
  have hd : ∀ v ∈ D.P.J, HasDerivWithinAt (D.X i) (D.V i v) D.P.J v :=
    fun _ h => (D.P.regular.dx h (D.label i)).hasDerivWithinAt
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    ((hc.mono (uIcc_subset_Icc D.P.zero ht)).intervalIntegrable)
    ((hc.mono (uIcc_subset_Icc ht hu)).intervalIntegrable)
  rw [increment hd hc ht, increment hd hc hu] at h
  rw [show (∫ v in t..u, D.V i v) = (D.X i u - D.X i 0) - (D.X i t - D.X i 0) by rw [← h]; abel]
  abel

lemma sub (hu : u ∈ D.P.J) : Icc 0 u ⊆ D.P.J := Icc_subset_Icc_right hu.2

/-- Equation (modified), including arbitrary truncations and zero time. -/
def group (hu : u ∈ D.P.J) : TestGroup k where
  t₀ := 0
  t₁ := u
  ht := hu.1
  N := (A.n:ℝ)^2
  hN := pow_pos D.P.nn _
  L₀ := A.D.B.L0
  hL₀ := A.D.B.hL0
  cls := D.keep
  x := D.X
  v := D.V
  u := D.U
  g := D.g
  F i := D.P.E (D.label i)
  B _ _ := 0
  hx_cont i := (D.P.cX _).mono (D.sub hu)
  hv_cont i := (D.P.cV _).mono (D.sub hu)
  hx_int i _ ha _ hb := D.X_diff i (D.sub hu ha) (D.sub hu hb)
  hv_eq i t _ := by unfold g; abel
  hsep i j _ h _ ht := D.P.rr (D.label.injective.ne h) (D.sub hu ht)
  hF_int i := ((D.P.cE _).mono (D.sub hu)).intervalIntegrable_of_Icc hu.1
  hB_int _ := intervalIntegrable_const
  hF_lip i j t _ := A.D.B.hE_lip_global t _ _
  hu_int i a ha b hb := by
    rw [D.U_diff i (D.sub hu ha) (D.sub hu hb)]
    simp only [Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) A.n), Finset.smul_sum, add_zero]
    rfl
  ht₀ := rfl
  s_le_one := hu.2.trans (D.P.duration.trans A.D.B.hT_le_one)
  hN3 := D.P.sample.trans (le_self_pow₀ D.R.one (by decide))
  G := 1
  hG := zero_le_one
  C₀ := A.M
  hC₀ := zero_lt_one.trans_le A.mass
  Emax := A.D.B.Emax
  hEmax := A.D.B.hEmax
  hB_zero _ _ := rfl
  hF_bound _ t _ := A.D.B.hE_bound_global t _
  hinit i := by
    rw [D.U_zero,X,Prefix.X,D.P.regular.initial]
    exact ⟨(norm_fst_le _).trans (D.R.init.compact _),(norm_snd_le _).trans (D.R.init.compact _)⟩

lemma group_scale (hu : u ∈ D.P.J) : (D.group hu).Z = D.R.N :=
  Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) A.n)
lemma group_net (hu : u ∈ D.P.J) {b : ℝ} (h : ∀ i, ∀ t ∈ Icc 0 u, ‖D.g i t‖ ≤ b) :
    IsNetGroup A.D.B.E A.D.B.L0 A.M A.D.B.Emax b ((A.n:ℝ)^2) u D.keep (D.group hu) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,h⟩

end Selection

end
end NewtonI.Net
