import NewtonI.Net.Initial

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

def entropy (N : ℝ) (J : ℕ) (d : ℝ) := ((J:ℝ)+1)*Real.log N+d⁻¹

lemma entropy_large {N d : ℝ} (hn : 3 ≤ N) (hd : 0 < d) (J : ℕ) :
    Real.log N ≤ entropy N J d := by
  have hl := one_le_log_of_three_le hn
  exact (le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg J))).trans
    (le_add_of_nonneg_right (inv_pos.mpr hd).le)

def Close {A : Cover.Family} {k : ℕ} (u x v : ℝ) (D F : Selection A k) : Prop :=
  (∀ i, ∀ t ∈ Icc 0 u, ‖D.X i t-F.X i t‖ ≤ x) ∧
  ∀ i, ∀ t ∈ Icc 0 u, ‖D.V i t-F.V i t‖ ≤ v

lemma Close.mono {A : Cover.Family} {k : ℕ} {u x v x' v' : ℝ} {D F : Selection A k}
    (h : Close u x v D F) (hx : x ≤ x') (hv : v ≤ v') : Close u x' v' D F :=
  ⟨fun i t ht => (h.1 i t ht).trans hx,fun i t ht => (h.2 i t ht).trans hv⟩

structure Admissible {A : Cover.Family} {k : ℕ} (D : Selection A k) (u b : ℝ) (J : ℕ) : Prop where
  duration : u ∈ D.P.J
  error : ∀ i, ∀ t ∈ Icc 0 u, ‖D.g i t‖ ≤ b
  levels : 0 < u → Sparse (D.group duration) J

/-- Fixed graph. Both constants precede the field, sample size,
family of histories, retained graph, and number of exceptional cells. -/
theorem fixed_graph (k : ℕ) (L M E : ℝ) (hl : 0 ≤ L) (hm : 0 < M) (he : 0 ≤ E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Cover.Family), A.D.B.L0 = L → A.M = M → A.D.B.Emax = E →
    3 ≤ (A.n:ℝ) → ∀ (u b d : ℝ), u ∈ A.I → (A.n:ℝ)⁻¹ ≤ b → (A.n:ℝ)⁻¹ ≤ d → d ≤ 1 →
    ∀ (J : ℕ) (c : Fin k → Fin k → Bool) (P : Selection A k → Prop),
      (∀ D, P D → D.keep = c ∧ Admissible D u b J) →
      Covered P (Real.exp (C*entropy A.n J d)) (Close u (C*d*b) (C*b)) := by
  obtain ⟨C₁,C₂,h₁,h₂,net⟩ := net_cover_strong (k:=k) L M E hl hm he
  let C := 1+C₁+2*C₂+initExponent k M
  have hi := init_nn k hm.le
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hc,?_⟩
  intro A hL hM hE hn u b d hu hb hd hd' J c P hP
  subst L M E
  have hn' : 0 < (A.n:ℝ) := by linarith
  have hb' := (inv_pos.mpr hn').trans_le hb
  have hdp := (inv_pos.mpr hn').trans_le hd
  have hlog := one_le_log_of_three_le hn
  have hN := entropy_large hn hdp J
  rcases hu.1.eq_or_lt with h|hs
  · subst u
    have grid := initial_grid P (fun D i => D.X i 0) (fun D i => D.V i 0)
      hm.le hn hd hb (by
        intro D _ i
        rw [Selection.X,Selection.V,Prefix.X,Prefix.V,D.P.regular.initial]
        exact ⟨(norm_fst_le _).trans (D.R.init.compact _),(norm_snd_le _).trans (D.R.init.compact _)⟩)
    apply grid.mono
    · exact Real.exp_le_exp.mpr (mul_le_mul (by unfold C; linarith) hN (by linarith) (by linarith))
    · intro D F _ _ h
      refine ⟨?_,?_⟩
      · intro i t ht
        have : t = 0 := le_antisymm ht.2 ht.1
        subst t
        exact (h.1 i).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hdp.le hc) hb'.le)
      · intro i t ht
        have : t = 0 := le_antisymm ht.2 ht.1
        subst t
        exact (h.2 i).trans (le_mul_of_one_le_left hb'.le hc)
  let Q := fun G : TestGroup k => ∃ D, P D ∧ ∃ h : u ∈ D.P.J, D.group h = G
  have hq : ∀ G, Q G → IsNetGroup A.D.B.E A.D.B.L0 A.M A.D.B.Emax b ((A.n:ℝ)^2) u c G := by
    rintro _ ⟨D,hD,h,rfl⟩
    rw [← (hP _ hD).1]
    exact D.group_net h (hP _ hD).2.error
  have hz : ∀ G, Q G → Sparse G J := by
    rintro _ ⟨D,hD,h,rfl⟩
    exact (hP _ hD).2.levels hs
  have hn2 : (A.n:ℝ) ≤ (A.n:ℝ)^2 := le_self_pow₀ (by linarith) (by decide)
  have hinv := inv_anti₀ hn' hn2
  obtain ⟨m,reps,hcard,mem,hit⟩ := net A.D.B.E A.D.B.hE_lip_global c _ u b
    (hn.trans hn2) hs (hu.2.trans A.D.B.hT_le_one) (hinv.trans hb)
    d (hinv.trans hd) hd' J Q hq hz
  have hcard' : (m:ℝ) ≤ Real.exp (C*entropy A.n J d) := by
    apply hcard.trans
    rw [Real.exp_le_exp,Real.log_pow]
    push_cast
    have hw : 0 ≤ entropy A.n J d := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*C₂ ≤ C by unfold C; linarith) hw)
    unfold entropy
    linarith only [mul_pos h₂ (inv_pos.mpr hdp)]
  have hrep : ∀ i, ∃ D, P D ∧ ∃ h : u ∈ D.P.J, D.group h = reps i := mem
  choose f hf hf' using hrep
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_image_le.trans
      (show (Finset.univ : Finset (Fin m)).card ≤ m by simp))).trans hcard'
  · intro D hD
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hD
    exact hf i
  · intro D hD
    have hp := (hP _ hD).2.duration
    obtain ⟨j,hj⟩ := hit (D.group hp) ⟨D,hD,hp,rfl⟩
    obtain ⟨h,heq⟩ := hf' j
    rw [← heq] at hj
    have hcc : C₁ ≤ C := by unfold C; linarith
    exact ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
      Close.mono (show Close u (C₁*d*b) (C₁*b) D (f j) from hj)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc hdp.le) hb'.le)
        (mul_le_mul_of_nonneg_right hcc hb'.le)⟩

end
end NewtonI.Net
