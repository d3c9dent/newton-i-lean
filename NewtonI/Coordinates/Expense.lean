import NewtonI.Coordinates.Reinsert

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

/-- The same tariff applies to a forest matching and to isolated prescribed pairs.
The price for a single matched impulse is at most a small power of N. -/
def FeeWindow (bg : Background) (d χ N : ℝ) :=
  let q := N^(-χ/10)
  ∀ m C δ ρ β μ η : ℝ, 0 ≤ m → m ≤ d*Real.log N → 0 ≤ C → C ≤ N^(χ/5000) →
    0 ≤ δ → δ ≤ 8*q → 0 ≤ ρ → ρ ≤ q → 0 ≤ β → β ≤ q → 0 ≤ μ → μ ≤ q →
    0 ≤ η → η ≤ 64*Real.log N*q →
    Room (N^(χ/1000)) (N^(χ/500)) (flat C) (lastFee m C δ ρ β μ η) (gate bg)

lemma fee_units {C q δ ρ β μ v : ℝ} (cv : C*C ≤ v) (vo : 1 ≤ v)
    (d : 0 ≤ δ) (hd : δ ≤ 8*q) (r : 0 ≤ ρ) (hr : ρ ≤ q)
    (hb : β ≤ q) (hm : μ ≤ q) :
    2 * tariff C δ ρ β + 4 * μ ≤ 172 * (v*q) := by
  have u : 10*δ+2*ρ ≤ 82*q := by linarith
  have f := mul_le_mul cv u (by positivity) (by linarith)
  have o := mul_le_mul_of_nonneg_right vo (r.trans hr)
  unfold tariff rem
  linarith only [hb,hm,f,o]

lemma fee_window (bg : Background) {d χ : ℝ} (hd : 0 ≤ d) (hx : 0 < χ) :
    ∀ᶠ N : ℝ in atTop, FeeWindow bg d χ N := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    PinMoment.log_budget (show χ/2500 + -χ/10 < -χ/20 by linarith) (show 0 ≤ 172*d+65 by positivity) 1,
    room (toll_pos (stages bg)) (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 1)
      (show χ/1000 + χ/2500 < χ/500 by linarith)
      (show χ/1000 + χ/2500 + -χ/20 < 0 by linarith)] with N n l b z
  have np : 0 < N := by linarith
  have lp := Real.log_pos n
  let q := N^(-χ/10)
  intro m C δ ρ β μ η m₀ hm c hc d₀ hδ r hρ t hβ s hμ a hη
  let v := N^(χ/2500)
  have cv : C*C ≤ v := by
    apply (mul_self_le_mul_self c hc).trans
    rw [← Real.rpow_add np,show χ/5000+χ/5000=χ/2500 by ring]
  have vo : 1 ≤ v := Real.one_le_rpow n.le (by positivity)
  have q₀ : 0 ≤ q := by unfold q; positivity
  have u := fee_units cv vo d₀ hδ r hρ hβ hμ
  have o : q ≤ v*q := le_mul_of_one_le_left q₀ vo
  have w := mul_le_mul_of_nonneg_left o (show 0 ≤ 64 * Real.log N by positivity)
  have y := mul_le_mul hm u (by unfold tariff rem; positivity) (by positivity)
  have g := o.trans (le_mul_of_one_le_left (q₀.trans o) l)
  apply z
  · unfold flat; positivity
  · unfold lastFee tariff rem; positivity
  · change 1 + 2*(C*C) ≤ 3*v
    linarith only [cv,vo]
  rw [one_mul]
  apply le_trans _ b
  rw [pow_one,Real.rpow_add np]
  change lastFee m C δ ρ β μ η ≤ (172*d+65) * Real.log N * (v*q)
  unfold lastFee
  linarith only [y,w,g,hη,hρ]

end
end NewtonI.Coordinates

