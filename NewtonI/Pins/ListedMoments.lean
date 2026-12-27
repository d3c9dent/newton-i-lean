import NewtonI.Pins.LayerFacts

/-! §6.2. Uniform off-matching moment at a pin or at a projected median.
No agreement of the two unconstrained periapsis times is required. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace Trial
variable {A : Cover.Family} {R S : Trial A} {e : Edge A.n} {i : ℕ}
  {bg : Background} {π t : ℝ}

/-- In the interval test a weak pin off the synchronising paths can be
retimed. Keep the speed test and pay for the moment by its total mass. -/
def ForestTime (R : Trial A) (bg : Background) (e : Edge A.n) (t : ℝ) : Prop :=
  t ∉ edgeException R e (d2 bg) ∨
    t ∈ edgeSupport R e ∧ t ∉ R.speedBad e ∩ edgeSupport R e ∧ R.G.star e ≤ R.N ^ (-R.L.a/2)

lemma ForestTime.speed (h : R.ForestTime bg e t) (w : R.G.w e ≤ R.N ^ (7/10:ℝ)) :
    t ∉ R.speedBad e := by
  rcases h with a | ⟨b,c,_⟩
  · exact edgeException_speed R e w a
  exact fun a => c ⟨a,b⟩

namespace PinFacts

lemma angle (f : R.PinFacts bg i) (ha : R.G.angle (pinParam bg i) e) :
    R.G.angle R.L e :=
  ⟨(f.iso e).mp ha.1, (Real.rpow_le_rpow_of_exponent_le R.one (neg_le_neg f.chi)).trans ha.2⟩

lemma nonbinary (f : R.PinFacts bg i)
    (h : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e) : ¬ R.P.tiny e := by
  intro hb
  have hq := R.binary_Q hb
  rw [show A.S = Pair.scale A.n from A.scale, Pair.scale, neg_div] at hq
  have hn : R.G.Q e ≤ R.N ^ (-(1/3:ℝ)+pinLevels bg (i+1)) := by
    rw [Real.rpow_add R.nn]
    exact hq.trans (mul_le_mul_of_nonneg_left f.floor (Real.rpow_nonneg R.nn.le _))
  exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
    (add_lt_add_of_le_of_lt (le_refl (-(1/3:ℝ))) (pinLevels_strictAnti bg (Nat.lt_succ_self i)))).not_ge
      (h.trans hn)

lemma atPin (f : R.PinFacts bg i) (s : R.Stopped)
    (hb : ¬ R.P.tiny e) (ha : ¬ R.G.angle (pinParam bg i) e)
    (hπ : π ∈ R.P.J)
    (hc : R.G.isolated R.L e → R.N ^ (-(1:ℝ)/10) ≤ R.G.w e →
      |π - R.G.τ e| ≤ R.N ^ d2 bg * R.G.h e)
    (hr : R.G.recent R.L e → R.N ^ (-R.L.a/2) < R.G.star e →
      ∃ u, u ∉ recentBad R e ∧ π = max u 0)
    {u : ℝ} (hu : u ≤ R.P.s) :
    (∫ x in Icc 0 u, |x - π| * (R.G.path e).D x) ≤
      R.N ^ (-(pinParam bg i).chi / 2) / 8 := by
  rw [integral_Icc_eq_integral_Ioc]
  have hj : Ioc 0 u ⊆ Ioc 0 R.P.s := Ioc_subset_Ioc_right hu
  by_cases h : R.G.angle R.L e
  · have low := R.angle_weight_lower s h
    have hw : R.N ^ (-(1:ℝ)/10) ≤ R.G.w e :=
      (Real.rpow_le_rpow_of_exponent_le R.one
        (by linarith only [R.sync_small.1] : -(1:ℝ)/10 ≤ 1/3 - 3*R.L.chi)).trans low
    have hθ : R.G.θ e ≤ R.N ^ (-(pinParam bg i).chi) :=
      (lt_of_not_ge (fun hθ => ha ⟨(f.iso e).mpr h.1,hθ⟩)).le
    exact (R.single_copy_moment_isolated s ⟨h.1,hb⟩ measurableSet_Ioc hj (hc h.1 hw) hθ).trans
      f.isolated
  exact (R.single_copy_moment_pin s hb h ((R.proposition_local s).classes e)
    measurableSet_Ioc hj hπ.1 hπ.2 hc hr).trans (f.rest e)

lemma off (f : R.PinFacts bg i) (s : R.Stopped)
    (hq : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e)
    (ha : ¬ R.G.angle (pinParam bg i) e)
    (ht : t ∉ edgeException R e (d2 bg)) {u : ℝ} (hu : u ≤ R.P.s) :
    (∫ x in Icc 0 u, |x - max t 0| * (R.G.path e).D x) ≤
      R.N ^ (-(pinParam bg i).chi / 2) / 8 :=
  f.atPin s (f.nonbinary hq) ha (R.pin_in_prefix ht)
    (fun hi hw => R.center_bound_pi_of_not_edgeException hi hw ht)
    (fun hr hd => ⟨t, edgeException_recent R e hr hd ht, rfl⟩) hu

lemma off_forest (f : R.PinFacts bg i) (s : R.Stopped)
    (hq : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e)
    (ha : ¬ R.G.angle (pinParam bg i) e)
    (ht : R.ForestTime bg e t) {u : ℝ} (hu : u ≤ R.P.s) :
    (∫ x in Icc 0 u, |x - max t 0| * (R.G.path e).D x) ≤
      R.N ^ (-(pinParam bg i).chi / 2) / 8 := by
  rcases ht with normal | ⟨g,_,low⟩
  · exact f.off s hq ha normal hu
  rw [integral_Icc_eq_integral_Ioc]
  refine (R.single_copy_moment_of_star_le measurableSet_Ioc (Ioc_subset_Ioc_right hu)
    (le_max_right t 0) (_root_.max_le g.2 R.P.origin) low).trans (le_trans ?_ (f.rest e))
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem off_both (f : R.PinFacts bg i) (g : S.PinFacts bg i)
    (r : R.Stopped) (s : S.Stopped)
    (hr : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e)
    (hs : S.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ S.G.Q e)
    (ar : ¬ R.G.angle (pinParam bg i) e) (as' : ¬ S.G.angle (pinParam bg i) e)
    (tr : R.ForestTime bg e t) (ts : S.ForestTime bg e t) :
    (∫ x in R.commonSet S, |x - max t 0| * R.kernel S e e x) ≤
      R.N ^ (-(pinParam bg i).chi / 2) := by
  have a := f.off_forest r hr ar tr (min_le_left _ S.P.s)
  have b := g.off_forest s hs as' ts (min_le_right R.P.s _)
  exact (R.kernel_moment_le (e := e) S (max t 0) measurableSet_Icc isCompact_Icc
    (R.common_left S) (R.common_right S)).trans
    ((mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by rw [show S.N = R.N from rfl]; ring))

lemma centre16 (f : R.PinFacts bg i) (tests : R.G.Tests (pinParam bg i))
    (hq : R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q e)
    (ha : R.G.angle (pinParam bg i) e)
    (hc : |π - R.G.τ e| ≤ A.b ^ centrePow bg * R.G.h e) :
    |π - R.G.τ e| ≤ R.N ^ (-pinLevels bg i) / 16 :=
  hc.trans ((mul_le_mul f.small
    (R.G.angular_window (pinParam bg i) f.sizes tests ha hq).1
    (R.G.hh e).le (Real.rpow_nonneg R.nn.le _)).trans f.shrink)

end PinFacts

/-- Integrated pointwise arithmetic-geometric mean over any measurable part
of the common prefix. -/
lemma kernel_on_part (R S : Trial A) (e : Edge A.n)
    {U : Set ℝ} (hm : MeasurableSet U) (hu : U ⊆ R.commonSet S) :
    (∫ x in U, R.kernel S e e x) ≤ 4 * (R.G.D e U + S.G.D e U) := by
  have u := hu.trans (R.common_left S)
  have v := hu.trans (R.common_right S)
  have hr := (R.G.path e).interval u (R.G.path e).cD
  have hs := (S.G.path e).interval v (S.G.path e).cD
  have h := setIntegral_mono_on (R.kernel_int S e e u v)
    ((hr.add hs).const_mul 4) hm (fun x hx => R.kernel_le_self (e := e) S (u hx) (v hx))
  rw [integral_const_mul] at h
  simp only [Pi.add_apply, integral_add hr hs] at h
  unfold Local.Edges.D
  rw [inter_eq_left.mpr (show U ⊆ (R.G.path e).J from u),
    inter_eq_left.mpr (show U ⊆ (S.G.path e).J from v)]
  exact h

lemma adjacent_on_part (R S : Trial A) (e : Edge A.n)
    {U : Set ℝ} (hm : MeasurableSet U) (hu : U ⊆ R.commonSet S) :
    (∑ l ∈ R.G.neighbors e, ∫ x in U, R.kernel S l l x) ≤
      4 * (R.G.totalD e U + S.G.totalD e U) := by
  refine (Finset.sum_le_sum (s := R.G.neighbors e)
    (fun l _ => R.kernel_on_part S l hm hu)).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rfl

end Trial
end
end NewtonI.Physical

