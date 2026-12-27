import NewtonI.Pins.Delay
/-! Uniform summation cost of the path in (syncmoment). -/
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
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

def price (N χ d a : ℝ) :=
  N ^ (-χ / 2) / 8 + Real.log N * delayCost N d a

lemma price_nn {N χ d a : ℝ} (h : 1 ≤ N) : 0 ≤ price N χ d a := by
  have l := Real.log_nonneg h
  have hp : 0 < N := zero_lt_one.trans_le h
  unfold price delayCost
  positivity

def Budget (bg : Background) (N : ℝ) : Prop :=
  ∀ i ≤ (Gcut bg), ∀ j < Powers.count (Gcut bg),
    8 * ((pinLimits bg).k:ℝ) * price N (pinParam bg i).chi (d2 bg) (pinA bg i j) ≤
      N ^ (-3 * pinA bg i j / 2)

lemma price_eventual (bg : Background) (k : ℕ)
    (hi : i ≤ (Gcut bg)) (hj : j < Powers.count (Gcut bg)) :
    ∀ᶠ n : ℕ in atTop,
      8 * (k:ℝ) * price n (pinParam bg i).chi (d2 bg) (pinA bg i j) ≤
        (n:ℝ) ^ (-3 * pinA bg i j / 2) := by
  let χ := (pinParam bg i).chi
  let a := pinA bg i j
  have hc : χ ≤ (1:ℝ)/10000 := by
    have h := (pinParam bg i).chi_le_ten_neg4
    norm_num at h
    exact h
  have hh : 0 < χ := (pinParam bg i).chi_pos
  obtain ⟨ha,hb,hu⟩ := pin_stage bg hi hj
  have ht : a < χ/10000 := hb.trans hu
  have hd := pin_d2_small bg (Nat.succ_le_succ hi)
  have h₀ : -χ/2 < -3*a/2 := by linarith only [ht,hh]
  have h₁ : 2*d2 bg - 2*a < -3*a/2 := by
    change 100000*pinLevels bg (i+1) < a at ha
    linarith only [ha,hd,pinLevels_pos bg (i+1)]
  have h₂ : -(1:ℝ)/50 < -3*a/2 := by linarith only [hc,ht]
  filter_upwards [eventually_const_mul_rpow_le (c:=3*(k:ℝ)) h₀,
    eventually_const_mul_log_mul_rpow_le (c:=72*(k:ℝ)) (by positivity) h₁,
    eventually_const_mul_log_mul_rpow_le (c:=48*(k:ℝ)) (by positivity) h₂] with n r s t
  change 8 * (k:ℝ) * price n χ (d2 bg) a ≤ (n:ℝ) ^ (-3*a/2)
  unfold price delayCost
  linarith only [r,s,t]

theorem budget_eventual (bg : Background) :
    ∀ᶠ n : ℕ in atTop, Budget bg (n:ℝ) := by
  apply all_upto (k:=(Gcut bg)) (p:=fun i n => ∀ j < Powers.count (Gcut bg),
    8 * ((pinLimits bg).k:ℝ) * price n (pinParam bg i).chi (d2 bg) (pinA bg i j) ≤
      (n:ℝ) ^ (-3*pinA bg i j/2))
  intro i hi
  have h := eventually_all.mpr (fun j : Fin (Powers.count (Gcut bg)) =>
    price_eventual bg (pinLimits bg).k hi j.isLt)
  filter_upwards [h] with n h j hj
  exact h ⟨j,hj⟩

end SyncPin
end
end NewtonI.Physical
