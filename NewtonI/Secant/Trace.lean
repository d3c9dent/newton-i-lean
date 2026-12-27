import NewtonI.Secant.Absorb

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}

def plus (e : Edge A.n) := if R.passing e then 1+R.G.θ e else 1
abbrev amp (e : Edge A.n) := Real.sqrt (R.plus e)
abbrev IC := Real.sqrt (64*R.Cdist)
abbrev RC := 2*(1+2*R.Cvel*R.IC)
lemma IC_nn : 0 ≤ R.IC := Real.sqrt_nonneg _
lemma RC_pos : 0 < R.RC := by
  have := R.vel_pos
  unfold RC IC
  positivity
lemma plus_one (e : Edge A.n) : 1 ≤ R.plus e := by
  unfold plus
  split
  · linarith [R.G.θ_pos e]
  · exact le_rfl
lemma amp_one (e : Edge A.n) : 1 ≤ R.amp e := Real.one_le_sqrt.mpr (R.plus_one e)
lemma amp_pos (e : Edge A.n) : 0 < R.amp e := zero_lt_one.trans_le (R.amp_one e)

lemma pass_speed (s : R.Stopped) (h : R.passing e) (ht : t ∈ R.P.J) :
    ‖R.P.v e.l e.r t‖ ≤ 2*R.Cvel*R.amp e := by
  have he : Real.sqrt (R.G.θ e) ≤ R.amp e := by
    apply Real.sqrt_le_sqrt
    rw [plus,ite_eq_left h]
    linarith
  have hf := (R.max_fall s h ht).trans
    ((mul_le_of_le_one_right (Real.sqrt_nonneg _) ((R.G.path e).scale_upper 0
      (R.G.path e).zero)).trans he)
  have ha : tidal A + 2 ≤ 2*R.Cvel := by
    rw [← R.vel_cost]
    unfold core
    linarith [A.mass,A.D.B.hEmax,tidal_nn A,Nat.cast_nonneg (α:=ℝ) R.q.K]
  linarith only [hf,R.relative s h ht,mul_le_mul_of_nonneg_right ha (R.amp_pos e).le,
    le_mul_of_one_le_right (tidal_nn A) (R.amp_one e)]

lemma inverse_cost (s : R.Stopped) (a : R.traceSize) (hb : ¬ R.P.tiny e)
    (ht : t ∈ R.P.J) {w : ℝ} (hw : (R.G.path e).Reach t w) :
    R.invR e t ≤ R.RC*R.amp e*(R.G.path e).due w := by
  obtain ⟨u,hu,hl,hr,hw⟩ := hw
  have hs : Icc u t ⊆ R.P.J := Icc_subset_Icc hu.1 ht.2
  have hi := (R.G.path e).impulse_paid R.dist_pos.le (R.distfn s a.1.1 hb)
    measurableSet_Icc hs hw
  have h₁ : 0 ≤ (R.G.path e).due w := Real.sqrt_nonneg _
  have h₂ := R.vel_pos
  have h₃ := R.amp_pos e
  have h₄ := R.IC_nn
  by_cases h : R.passing e
  · have hn := (R.inv_mono e hu ht hl (fun _ hx => R.pass_speed s h (hs hx))).trans
      (add_le_add hr (mul_le_mul_of_nonneg_left hi
        (show 0 ≤ 2*R.Cvel*R.amp e by positivity)))
    refine hn.trans ?_
    change (R.G.path e).due w + 2*R.Cvel*R.amp e*(R.IC*(R.G.path e).due w) ≤ _
    unfold RC
    linarith only [le_mul_of_one_le_left h₁ (R.amp_one e),
      show 0 ≤ R.Cvel*R.amp e*R.IC*(R.G.path e).due w by positivity,h₁]
  · have hh : ¬ R.G.isolated R.L e := fun he => h ⟨he,hb⟩
    apply (R.weak_mono s a hh hu ht hl).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add hr
      (mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*R.Cvel by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right R.RC_pos.le (R.amp_one e)) h₁)
    change 2*((R.G.path e).due w + 2*R.Cvel*(R.IC*(R.G.path e).due w)) ≤ _
    unfold RC
    exact le_of_eq (by ring)

/-- Eq. trace, with inverse and impulse constants listed separately.
The impulse is expressed after multiplication by N. -/
structure Trace (e : Edge A.n) (B : Set ℝ) (U V : ℝ) : Prop where
  measurable : MeasurableSet B
  sub : B ⊆ R.P.J
  nn : 0 ≤ U
  inverse : ∀ t ∈ B, R.invR e t ≤ U
  impulse : R.N*(∫ x in B, (R.G.path e).i x) ≤ V

theorem block_trace (s : R.Stopped) (a : R.traceSize) (hb : ¬ R.P.tiny e)
    {k : ℕ} (hk : 1 ≤ k) :
    R.Trace e ((R.G.path e).slice k)
      (R.RC*R.amp e*(R.G.path e).due ((R.G.path e).dual k))
      (R.IC*(R.G.path e).due ((R.G.path e).mass k)) :=
  ⟨(R.G.path e).slice_meas _,(R.G.path e).slice_sub _,
    mul_nonneg (mul_pos R.RC_pos (R.amp_pos _)).le (Real.sqrt_nonneg _),
    fun _ h => R.inverse_cost s a hb h.2 ((R.G.path e).block_reach hk h),
    (R.G.path e).impulse_paid R.dist_pos.le (R.distfn s a.1.1 hb) ((R.G.path e).slice_meas _)
      ((R.G.path e).slice_sub _) ((R.G.path e).paid k).2.2⟩

theorem full_trace (s : R.Stopped) (a : R.traceSize) (hb : ¬ R.P.tiny e) :
    R.Trace e R.P.J
      (R.RC*R.amp e*(R.G.path e).due (R.G.path e).raw.mass)
      (R.IC*(R.G.path e).due (R.G.path e).raw.mass) :=
  ⟨measurableSet_Icc,Subset.rfl,
    mul_nonneg (mul_pos R.RC_pos (R.amp_pos _)).le (Real.sqrt_nonneg _),
    fun _ h => R.inverse_cost s a hb h ((R.G.path e).whole h),
    (R.G.path e).impulse_paid R.dist_pos.le (R.distfn s a.1.1 hb) measurableSet_Icc
      Subset.rfl (R.G.path e).full_paid.2⟩

theorem any_trace (s : R.Stopped) (a : R.traceSize) (e : Edge A.n) :
    R.Trace e R.P.J (A.b^102*(R.G.path e).due (R.G.w e))
      (A.b^100*(R.G.path e).due (R.G.w e)) := by
  refine ⟨measurableSet_Icc,Subset.rfl,mul_nonneg (pow_pos A.bp _).le (Real.sqrt_nonneg _),
    fun _ h => R.polynomial_trace s a e h,?_⟩
  exact (mul_le_mul_of_nonneg_left ((R.G.path e).i_sub Subset.rfl) R.nn.le).trans
    (R.physical_impulse s e)

end
end NewtonI.Physical.Trial
