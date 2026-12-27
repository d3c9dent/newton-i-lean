import NewtonI.Selection.Families

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

variable (P : Ranks) {c B α ε : ℝ}
set_option maxHeartbeats 2800000

/-- Apply the shared finite selection bound before restricting to physical
pairs. A bad set on a diagonal may always be taken empty. -/
theorem proposition_selection (ha : P.Tilt α) (he : 0 < ε) (he' : ε < α/10)
    (k : ℕ) (hd : 0 < d) :
    ∀ᶠ B : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧
    c₀ ≤ CoulombR3.Section2.selectionCut29 ε ∧
    ∀ c : ℝ, 0 < c → c < c₀ → ∀ᶠ n : ℕ in atTop,
    ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
    R.rankControl P c B → R.Retains P c B α ε k d := by
  filter_upwards [eventually_ge_atTop 2,eventually_gt_atTop (404/d),
    large_square29 he (8*(k:ℝ)^2)] with B hb hbd hbk
  have hb' : 404/B < d := (div_lt_iff₀ (by linarith : 0 < B)).mpr
    (by linarith [(div_lt_iff₀ hd).mp hbd])
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min 1 (ε/(600*Real.log 2)),lt_min one_pos (by positivity), le_rfl, ?_⟩
  intro c hc h₀
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp h₀
  have ht : 300*c*Real.log 2 < ε/2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 600*Real.log 2)).mp hc₂]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (retained_mass29 P.hk P.hd P.hu
    ha.1 he he' k hb hb' hbk hc hc₁.le ht ha.2.1 ha.2.2 (1/2) (by norm_num))] with n h
  intro A hn R ctrl E hE bad D a s cases
  subst n
  let q := timeBad29 R.eventμ R.timeTag E
  have nn : ∀ e l, 0 ≤ q e l := fun _ _ => measureReal_nonneg
  have up : ∀ e l, q e l ≤ 1 := fun _ _ => measureReal_le_one
  have bound : ∀ e, ∑ l, R.partW e l * q e l ≤ R.N^(-d) * R.eventW e :=
    fun e => (R.bad_total E hE e).le.trans (bad e)
  have t := h (G:=Complete A.n) _ (R.marked_sub P.ν) _ (zero_lt_one.trans_le (R.cap_ge P))
    _ R.event_pos _ R.part_nn R.part_sum q nn up bound ctrl D a s cases
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at t
  refine t.trans (Finset.sum_le_sum ?_)
  intro H _
  split
  next hx =>
    have hp : R.Chosen P c B α ε D s H := hx
    rw [ite_eq_left hp]
    apply le_of_eq
    exact congrArg (fun x => selectionMass (R.marked P.ν) D P.r a (R.paperWeight P c B) H * x)
      (assigned_eq29 R.eventμ R.timeTag E hE H).symm
  next hx =>
    have hp : ¬ R.Chosen P c B α ε D s H := hx
    rw [ite_eq_right hp]

end
end NewtonI.Physical.Trial
