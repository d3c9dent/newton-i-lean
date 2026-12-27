import CoulombR3.Section1.Net

/-! Newton-I, §3.1. Adapted from CoulombR3.Section1.{Defs,Weights,Net}.
The code scale N is the square of the particle number Z. Interactions are
attractive and the graph can be an arbitrary retained subset. -/
open scoped BigOperators Classical
open MeasureTheory Set
open CoulombR3.Section1 hiding
  GroupSystem TestGroup IsNetGroup
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 1600000

structure GroupSystem (k : ℕ) where
  t₀ : ℝ
  t₁ : ℝ
  ht : t₀ ≤ t₁
  N : ℝ
  hN : 0 < N
  L₀ : ℝ
  hL₀ : 0 ≤ L₀
  cls : Fin k → Fin k → Bool
  x : Fin k → ℝ → R3
  v : Fin k → ℝ → R3
  u : Fin k → ℝ → R3
  g : Fin k → ℝ → R3
  F : Fin k → ℝ → R3
  B : Fin k → ℝ → R3
  hx_cont : ∀ i, ContinuousOn (x i) (Icc t₀ t₁)
  hv_cont : ∀ i, ContinuousOn (v i) (Icc t₀ t₁)
  hx_int : ∀ i, ∀ a ∈ Icc t₀ t₁, ∀ b ∈ Icc t₀ t₁,
    x i b - x i a = ∫ t in a..b, v i t
  hv_eq : ∀ i, ∀ t ∈ Icc t₀ t₁, v i t = u i t + g i t
  hsep : ∀ i j, cls i j = true → i ≠ j → ∀ t ∈ Icc t₀ t₁, 0 < ‖x i t - x j t‖
  hF_int : ∀ i, IntervalIntegrable (F i) volume t₀ t₁
  hB_int : ∀ i, IntervalIntegrable (B i) volume t₀ t₁
  hF_lip : ∀ i j, ∀ t ∈ Icc t₀ t₁, ‖F i t - F j t‖ ≤ L₀ * ‖x i t - x j t‖
  hu_int : ∀ i, ∀ a ∈ Icc t₀ t₁, ∀ b ∈ Icc t₀ t₁,
    u i b - u i a = ∫ t in a..b,
      ((-((Real.sqrt N)⁻¹)) • ∑ j ∈ Finset.univ.filter (fun j => cls i j = true ∧ i ≠ j),
        coulombK (x i t - x j t) + F i t + B i t)

namespace GroupSystem

variable {k : ℕ} (S : GroupSystem k)

/-- The compact time interval `J = [t₀, t₁]`. -/
def J : Set ℝ := Icc S.t₀ S.t₁

/-- The relation `i ~ j`: distinct particles in the chosen interaction graph. -/
def sim (i j : Fin k) : Prop := S.cls i j = true ∧ i ≠ j

instance (i j : Fin k) : Decidable (S.sim i j) :=
  inferInstanceAs (Decidable (S.cls i j = true ∧ i ≠ j))

/-- The set of interaction partners `{j | j ~ i}` of label `i`. -/
def partners (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => S.cls i j = true ∧ i ≠ j)

lemma mem_partners {i j : Fin k} : j ∈ S.partners i ↔ S.sim i j := by
  simp [partners, sim]

/-- Pairwise distance `r_{ij}(t) = |x_i(t) - x_j(t)|`. -/
noncomputable def r (i j : Fin k) (t : ℝ) : ℝ := ‖S.x i t - S.x j t‖

/-- The right-hand side `u_i'(t)` of the velocity ODE \eqref{eq:modified}. -/
noncomputable def uDeriv (i : Fin k) (t : ℝ) : R3 :=
  (-((Real.sqrt S.N)⁻¹)) • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t) + S.F i t + S.B i t

lemma coulombK_continuousOn {i j : Fin k} (h : S.sim i j) :
    ContinuousOn (fun t => coulombK (S.x i t - S.x j t)) S.J := by
  unfold coulombK
  have hsub : ContinuousOn (fun t => S.x i t - S.x j t) S.J :=
    (S.hx_cont i).sub (S.hx_cont j)
  refine ContinuousOn.smul (M := ℝ) ?_ hsub
  refine ContinuousOn.inv₀ (hsub.norm.pow 3) ?_
  intro t ht
  exact pow_ne_zero 3 (ne_of_gt (S.hsep i j h.1 h.2 t ht))

lemma continuousOn_finset_sum_r3 {ι : Type*} (s : Finset ι) {f : ι → ℝ → R3} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have h3 : ContinuousOn (fun x => f a x + ∑ i ∈ s, f i x) t := h1.add h2
    simpa only [Finset.sum_insert ha] using h3

lemma coulombSum_continuousOn (i : Fin k) :
    ContinuousOn (fun t => (-((Real.sqrt S.N)⁻¹)) • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t)) S.J := by
  refine ContinuousOn.const_smul ?_ (-((Real.sqrt S.N)⁻¹))
  exact continuousOn_finset_sum_r3 (S.partners i) fun j hj =>
    S.coulombK_continuousOn ((S.mem_partners).mp hj)

lemma uDeriv_intervalIntegrable (i : Fin k) :
    IntervalIntegrable (S.uDeriv i) volume S.t₀ S.t₁ := by
  have hc : IntervalIntegrable
      (fun t => (-((Real.sqrt S.N)⁻¹)) • ∑ j ∈ S.partners i, coulombK (S.x i t - S.x j t)) volume S.t₀ S.t₁ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le S.ht]
    exact S.coulombSum_continuousOn i
  exact (hc.add (S.hF_int i)).add (S.hB_int i)

lemma hu_cont (i : Fin k) : ContinuousOn (S.u i) S.J := by
  have hbase : ContinuousOn (fun t => S.u i S.t₀ + ∫ s in S.t₀..t, S.uDeriv i s) S.J := by
    refine continuousOn_const.add ?_
    have hint : ∀ t ∈ uIcc S.t₀ S.t₁, IntervalIntegrable (S.uDeriv i) volume S.t₀ t := by
      intro t ht
      exact (S.uDeriv_intervalIntegrable i).mono_set (uIcc_subset_uIcc_left ht)
    have hcont := intervalIntegral.continuousOn_primitive_interval'
      (S.uDeriv_intervalIntegrable i) (left_mem_uIcc)
    rw [uIcc_of_le S.ht] at hcont
    exact hcont
  refine hbase.congr fun t ht => ?_
  have heq := S.hu_int i S.t₀ ⟨le_rfl, S.ht⟩ t ht
  simp only [uDeriv, partners] at *
  have : S.u i t = S.u i S.t₀ + (S.u i t - S.u i S.t₀) := by abel
  rw [this, heq]

abbrev Z : ℝ := Real.sqrt S.N
lemma hZ : 0 < S.Z := Real.sqrt_pos_of_pos S.hN

end GroupSystem

structure TestGroup (k : ℕ) extends GroupSystem k where
  ht₀ : t₀ = 0
  s_le_one : t₁ ≤ 1
  hN3 : 3 ≤ N
  G : ℝ
  hG : 0 ≤ G
  C₀ : ℝ
  hC₀ : 0 < C₀
  Emax : ℝ
  hEmax : 0 ≤ Emax
  hB_zero : ∀ i t, B i t = 0
  hF_bound : ∀ i, ∀ t ∈ Icc t₀ t₁, ‖F i t‖ ≤ Emax

  hinit : ∀ i, ‖x i 0‖ ≤ C₀ ∧ ‖u i 0‖ ≤ C₀

def IsNetGroup {k : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax b N s : ℝ)
    (cls : Fin k → Fin k → Bool) (TG : TestGroup k) : Prop :=
  TG.N = N ∧ TG.t₁ = s ∧ TG.L₀ = L₀ ∧ TG.C₀ = C₀ ∧ TG.Emax = Emax ∧
    TG.G = 1 ∧ TG.cls = cls ∧
    (∀ i t, TG.F i t = E t (TG.x i t)) ∧
    (∀ i, ∀ t ∈ TG.J, ‖TG.g i t‖ ≤ b)

end
end NewtonI.Net
