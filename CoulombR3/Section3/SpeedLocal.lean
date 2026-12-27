import CoulombR3.Section3.SpeedBin
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

def width (r : Coordinates.Range) (B : ExtendedBackground) := 2*sizeR r B
lemma width_one (r : Coordinates.Range) (B : ExtendedBackground) : 1 ≤ width r B := by
  unfold width sizeR
  linarith [(boundsR B.toVlasovBackground r.β).1]

def Near (r : Coordinates.Range) (B : ExtendedBackground) (e : LocalEdge P) (Q : ℝ) :=
  P.N^(-(1/3:ℝ)) ≤ Q ∧ ∃ t ∈ Icc 0 P.t₁,
    ‖history P t e.left-history P t e.right‖ ≤ width r B * Q

lemma near (bd : TreeVolume.Bounded r B A n) (x : r.Prefixes B A P)
    (ht : t ∈ Icc 0 P.t₁) (l : P.qScale e.left e.right t ≤ Q) : Near r B e Q := by
  have a := bd P x _ _ e.property.2.2 t ht
  have b := (bd P x _ _ e.property.2.2.symm t ht).root
  refine ⟨a.lower.trans l,t,ht,?_⟩
  rcases min_le_iff.mp l with u|u
  · have g : ‖history P t e.left-history P t e.right‖ ≤ width r B := by
      rw [width,two_mul]
      exact (norm_sub_le ..).trans (add_le_add a.root b)
    exact g.trans (le_mul_of_one_le_right (zero_le_one.trans (width_one ..)) u)
  have a₁ : 0 ≤ P.r e.left e.right t := norm_nonneg _
  have a₂ := norm_nonneg (P.vRel e.left e.right t)
  have a₃ := inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r e.left e.right t))
  change max (P.r e.left e.right t) ‖P.vRel e.left e.right t‖ ≤ _
  refine le_trans (max_le (by linarith : P.r _ _ _ ≤ Q) (by linarith)) ?_
  exact le_mul_of_one_le_left (by linarith) (width_one ..)

def logOK (p : LocalTestParams) (A N : ℝ) := A * Real.log N ≤ N^(p.a/2)
lemma logs (p : LocalTestParams) (ap : 0 < A) : ∀ᶠ n : ℕ in atTop, logOK p A n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (PinMoment.log_budget (half_pos p.a_pos) ap.le 1)] with n h
  simpa only [logOK,pow_one,Real.rpow_zero,mul_one] using h

include tr in
lemma d_bin (lg : logOK p A P.N) (low : LocalEdge.dyadicScale j ≤ P.N^(-p.sigma))
    (pay : P.N^(-p.a) ≤ Dt e B.Tbar (e.scaleWindow j) P.t₁) :
    P.N^(p.sigma/2) ≤ Section3.weight B A e := by
  rw [Dend _ _ tr.nn] at pay
  have np := P.hN
  have nn : 0 ≤ Section3.weight B A e := by rw [← tr.bill e]; exact measureReal_nonneg
  have q : 0 ≤ LocalEdge.dyadicScale j := by unfold LocalEdge.dyadicScale; positivity
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np (p.a/2-p.sigma))
  refine le_trans ?_ ((pay.trans (bin_le tr _ _)).trans ?_)
  · rw [← Real.rpow_add np]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [tr.three]) ?_
    unfold LocalTestParams.a LocalTestParams.rho; linarith [p.sigma_pos]
  rw [sub_eq_add_neg,Real.rpow_add np]
  exact mul_le_mul_of_nonneg_right (mul_le_mul lg low q (by positivity)) nn

end
end CoulombR3.Section3.VelocityTest
