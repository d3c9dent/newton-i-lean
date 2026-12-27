import NewtonI.Coarse.Exterior

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

open Rough
abbrev allowance (bg : Physical.Background) (n : ℕ) := (n:ℝ)^nu bg

lemma nu_cost (bg : Physical.Background) : 10000 * nu bg < 1/100000000 := by
  have h := lam_small bg
  norm_num at h
  unfold nu
  linarith

lemma up (bg : Physical.Background) : Tendsto (allowance bg) atTop atTop :=
  (tendsto_rpow_atTop (nu_pos bg)).comp tendsto_natCast_atTop_atTop

lemma absorb {n : ℕ} (hn : 1 ≤ (n:ℝ)) {i : ℕ} {c : ℝ}
    (p : Cost (allowance bg n) i c) (l : i ≤ 10000) : c ≤ Rough.cap n := by
  refine (p.up l).bound.trans ?_
  rw [allowance,←Real.rpow_mul_natCast (zero_le_one.trans hn)]
  apply Real.rpow_le_rpow_of_exponent_le hn
  push_cast
  linarith only [nu_cost bg]

lemma large (bg : Physical.Background) :
    ∀ᶠ n : ℕ in atTop, Large n (allowance bg n) ∧ Real.log n ≤ allowance bg n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
    (up bg).eventually_ge_atTop 10000000,
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (nu_pos bg)).bound (show (0:ℝ)<1 by norm_num))] with n h k b
  have f := (Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans h
  refine ⟨⟨h,k,?_⟩,?_⟩
  · rw [allowance,←Real.rpow_mul_natCast (zero_le_one.trans f)]
    apply Real.rpow_le_rpow_of_exponent_le f
    push_cast
    linarith only [nu_cost bg]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg f),one_mul,
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans f) (nu bg))] using b

lemma paid (h : P.q = qChoice bg err h₀) :
    Predict.slack bg A ≤ allowance bg A.n := by
  have v := d2_le_chi_div_200 bg
  unfold chiMin at v
  rw [Predict.slack,P.scale,h]
  change (P.N^kappa bg err)^centrePow bg ≤ P.N^nu bg
  rw [←Real.rpow_mul_natCast (zero_le_one.trans P.one)]
  exact Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [v,nu_pos bg,(pin_kappa_small bg h₀).2])

lemma b_le (h : P.q = qChoice bg err h₀) : A.b ≤ allowance bg A.n :=
  (le_self_pow₀ A.b1 (by unfold centrePow; omega)).trans (paid h)

lemma boost_le (h : P.q = qChoice bg err h₀) (m : Physical.Matches bg A A.n) :
    A.b^(2*Physical.Prefix.profilePower A) ≤ allowance bg A.n := by
  refine (pow_le_pow_right₀ A.b1 ?_).trans (paid h)
  rw [Physical.Prefix.profilePower,matches_profile m]
  unfold centrePow Settings.power; omega

lemma depth_le (h : P.q = qChoice bg err h₀) : P.N^df bg err ≤ allowance bg A.n := by
  have a := b_le h
  rw [P.scale,h] at a
  exact (Real.rpow_le_rpow_of_exponent_le P.one (df_le_kappa bg h₀)).trans a

end
end NewtonI.Coarse
