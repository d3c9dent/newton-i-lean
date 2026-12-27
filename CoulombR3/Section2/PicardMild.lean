import CoulombR3.Section2.PicardLimit
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ} {f g : ℝ → PhasePoint → ℝ}
structure Mild (p : PhasePoint → ℝ) (R L T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop
    extends Box R L T f where
  fixed : ∀ t ∈ Icc 0 T, ∀ z, f t z = update p toBox t z

theorem Mild.initial (h : Mild p R L T f) (ht : 0 ≤ T) : f 0 = p := by
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
  funext z
  rw [h.fixed 0 hz,update,h.toBox.back_eq hz,(h.toBox.flow hz).initial hz]

theorem Mild.unique (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    (h : Mild p R L T f) (k : Mild p R L T g) :
    ∀ t ∈ Icc 0 T, f t = g t := by
  have e (n : ℕ) : ∀ t ∈ Icc 0 T, ∀ z, ‖f t z-g t z‖ ≤ err L n := by
    induction n with
    | zero =>
      intro t ht z
      exact (norm_sub_le ..).trans ((add_le_add (h.bd t ht z) (k.bd t ht z)).trans_eq
        (by simp [err,two_mul]))
    | succ n ih =>
      intro t ht z
      rw [h.fixed t ht,k.fixed t ht]
      exact (a.contract hk h.toBox k.toBox (en h.pos n) ih t ht z).trans_eq
        (by unfold err; rw [pow_succ]; ring)
  intro t ht
  funext z
  apply sub_eq_zero.mp
  exact norm_le_zero_iff.mp (ge_of_tendsto (vanishes L) (Eventually.of_forall fun n => e n t ht z))

theorem local_picard (hp : HasCompactSupport p) (hc : ContDiff ℝ 1 p)
    (hn : ∀ z, 0 ≤ p z) (hp0 : IsProbabilityMeasure (phaseDensity p)) :
    ∃ R L T, 0 < T ∧ T ≤ 1 ∧ ∃ a : Seed p R L, ∃ hk : K R L*T ≤ 1/2,
      ∃ f : ℝ → PhasePoint → ℝ, Mild p R L T f ∧ f 0 = p ∧
        IsProbabilityMeasure (phaseDensity (f 0)) ∧
        (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z) ∧
        (∀ n t, t ∈ Icc 0 T → ∀ z, ‖(a.seq hk n).val t z - f t z‖ ≤ err L n) ∧
        ∀ g, Mild p R L T g → ∀ t ∈ Icc 0 T, f t = g t := by
  obtain ⟨R,L,a⟩ := seed_of_smooth hp hc
  let T := min 1 ((1/2)/K R L)
  have h := kp R L
  have ht : 0 < T := by unfold T; positivity
  have hk : K R L*T ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ h).mp (min_le_right ..)
  obtain ⟨f,b,e,r⟩ := a.limit_exists hk
  have H : Mild p R L T f := ⟨b,e⟩
  refine ⟨R,L,T,ht,min_le_left ..,a,hk,f,H,H.initial ht.le,by rwa [H.initial ht.le],?_,r,
    fun _ k => Mild.unique a hk H k⟩
  intro t h' z
  rw [e _ h']
  exact hn _
end Picard
end
end CoulombR3.Section2.Background
