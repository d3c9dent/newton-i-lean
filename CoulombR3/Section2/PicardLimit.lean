import CoulombR3.Section2.PicardStep
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace CoulombR3.Section2.Background
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ}
def err (L : ℝ) (n : ℕ) := 2*L * (1/2:ℝ)^n

theorem vanishes (L : ℝ) : Tendsto (err L) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 2*L * (1/2:ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*L)

theorem en (hl : 0 ≤ L) (n : ℕ) : 0 ≤ err L n := by unfold err; positivity

namespace Seed
variable (a : Seed p R L) (hk : K R L*T ≤ 1/2)
def seq : ℕ → {f // Box R L T f}
  | 0 => ⟨fun _ => p,a.init T⟩
  | n+1 => let F := seq n
           ⟨update p F.property,a.step hk F.property⟩

include a hk
theorem rate (n m : ℕ) (hn : n ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ‖(a.seq hk n).val t z - (a.seq hk m).val t z‖ ≤ err L n := by
  induction n generalizing m t z with
  | zero =>
    refine (norm_sub_le ..).trans ((add_le_add ((a.seq hk 0).property.bd _ ht z)
      ((a.seq hk m).property.bd _ ht z)).trans_eq ?_)
    simp [err,two_mul]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h := a.contract hk (a.seq hk n).property (a.seq hk m).property
        (en (zero_le_one.trans a.l) n) (ih m (by omega)) t ht z
      exact h.trans_eq (by unfold err; rw [pow_succ];ring)

theorem limit_exists :
    ∃ f : ℝ → PhasePoint → ℝ, ∃ h : Box R L T f,
      (∀ t ∈ Icc 0 T, ∀ z, f t z = update p h t z) ∧
      ∀ n t, t ∈ Icc 0 T → ∀ z, ‖(a.seq hk n).val t z - f t z‖ ≤ err L n := by
  let u := fun n => (a.seq hk n).val
  let f := fun t z => limUnder atTop (fun n => u n t z)
  have hl : 0 ≤ L := zero_le_one.trans a.l
  have htend (t) (ht : t ∈ Icc 0 T) (z) :
      Tendsto (fun n => u n t z) atTop (𝓝 (f t z)) := by
    have hc : CauchySeq (fun n => u n t z) := cauchySeq_of_le_tendsto_0' (err L)
      (fun n m hnm => by rw [dist_eq_norm]; exact a.rate hk n m hnm t ht z) (vanishes L)
    exact hc.tendsto_limUnder
  have hr (n : ℕ) (t) (ht : t ∈ Icc 0 T) (z) : ‖u n t z - f t z‖ ≤ err L n := by
    apply le_of_tendsto (tendsto_const_nhds.sub (htend t ht z)).norm
    filter_upwards [eventually_ge_atTop n] with m hm using a.rate hk n m hm t ht z
  have hu : TendstoUniformlyOn (fun n => uncurry (u n)) (uncurry f) atTop (Icc 0 T ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [(vanishes L).eventually (gt_mem_nhds he)] with n hn
    intro x hx
    rw [dist_comm,dist_eq_norm]
    exact (hr n x.1 hx.1 x.2).trans_lt hn
  have H : Box R L T f := by
    refine ⟨⟨hl,hu.continuousOn (Eventually.frequently (Eventually.of_forall
      fun n => (a.seq hk n).property.cont)),?_,?_⟩,?_⟩
    · intro t ht z
      exact le_of_tendsto (htend t ht z).norm (Eventually.of_forall fun n =>
        (a.seq hk n).property.bd t ht z)
    · intro t ht z hz
      by_contra hn
      apply hz
      exact tendsto_nhds_unique (htend t ht z)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
          (not_ne_iff.mp (fun ne => hn ((a.seq hk n).property.supp t ht z ne))).symm))
    · intro t ht z w
      exact le_of_tendsto ((htend t ht z).sub (htend t ht w)).norm
        (Eventually.of_forall fun n => (a.seq hk n).property.lip t ht z w)
  refine ⟨f,H,?_,hr⟩
  intro t ht z
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hh := ((htend t ht z).comp (tendsto_add_atTop_nat 1)).sub
    (tendsto_const_nhds (x := update p H t z))
  apply le_of_tendsto_of_tendsto hh.norm (vanishes L)
  exact Eventually.of_forall fun n =>
    (a.contract hk (a.seq hk n).property H (en hl n) (hr n) t ht z).trans
      (half_le_self (en hl n))
end Seed
end Picard
end
end CoulombR3.Section2.Background
