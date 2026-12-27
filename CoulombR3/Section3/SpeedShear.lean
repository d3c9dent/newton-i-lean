import CoulombR3.Section3.SpeedFar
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

variable {D I₀ : Full n}
    (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pr : Prepared r B A D₀ Z M₀ hn hc)

lemma pay_constant {x y : ℝ} (small : x < y) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^x ≤ (n:ℝ)^y := by
  filter_upwards [tendsto_rpow_atTop (sub_pos.mpr small) |>.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)) |>.eventually (eventually_ge_atTop C),
    eventually_ge_atTop 1] with n h p
  have pn : 0 < (n:ℝ) := by exact_mod_cast p
  have u : C ≤ (n:ℝ)^(y-x) := h
  exact (mul_le_mul_of_nonneg_right u (Real.rpow_nonneg pn.le _)).trans_eq
    (by rw [←Real.rpow_add pn,sub_add_cancel])

include tr in
lemma actual_spread (bd : TreeVolume.Bounded r B A n) (x : r.Prefixes B A P)
    (ht : t ∈ Icc (-P.pulseInitialWindow e.left e.right B.Tbar) P.t₁) :
    ‖(actual P e.left t).1-(actual P e.right t).1‖ ≤
      (1+sizeR r B)*P.r e.left e.right (pin t) := by
  have nn := tr.nn
  have k := bd P x _ _ e.property.2.2 _ (show pin t ∈ Icc 0 P.t₁ from
    ⟨le_max_right ..,max_le ht.2 nn⟩)
  let u := P.vRel e.left e.right (pin t)
  let Q := P.qScale e.left e.right
  let R := P.r e.left e.right
  have qp : 0 < Q (pin t) := (Real.rpow_pos_of_pos P.hN _).trans_le k.lower
  have rp : 0 ≤ R (pin t) := norm_nonneg _
  have a : |min t 0| * Q (pin t) ≤ R (pin t) := by
    rcases le_total t 0 with b|b
    · rw [min_eq_left b,abs_of_nonpos b]
      apply (le_div_iff₀ qp).mp
      rw [show pin t = 0 from max_eq_right b]
      exact (neg_le.mp ht.1).trans (min_le_right ..)
    rwa [min_eq_right b,abs_zero,zero_mul]
  have c : 1 ≤ sizeR r B := (boundsR _ _).1
  have d : ‖u‖ ≤ sizeR r B * Q (pin t) := vel_scale c k.phase.2.2
  have l : ‖min t 0 • u‖ ≤ sizeR r B * R (pin t) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left d (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left a (zero_le_one.trans c))
  change ‖P.x e.left (pin t) + min t 0 • P.v e.left (pin t) -
       (P.x e.right (pin t) + min t 0 • P.v e.right (pin t))‖ ≤ _
  rw [add_sub_add_comm,←smul_sub,add_mul,one_mul]
  exact (norm_add_le ..).trans (add_le_add le_rfl l)

include tr
lemma second_near (bd : TreeVolume.Bounded r B A n) (x : r.Prefixes B A P)
    (paid : (1+sizeR r B) * here n ≤ TreeVolume.allowance n)
    (out₁ : Outbound B A P) (ht : s ∈ Kick.span B)
    (hit : P.N^(-(1/1000:ℝ)) ≤ Rt e B.T B.Tbar A P.t₁) :
    ∃ t ∈ Icc (-B.Tbar) P.t₁, lag n ≤ |t-s| ∧
      ‖(actual P e.left t).1-(actual P e.right t).1‖ ≤ 2*TreeVolume.allowance n := by
  obtain ⟨t,l,f,j⟩ := second_time tr out₁ ht hit
  have a : min (max t 0) P.t₁ = pin t := min_eq_left (max_le l.2 tr.nn)
  unfold Pins.scaleAt at j
  rw [a] at j
  refine ⟨t,⟨(neg_le_neg (min_le_left ..)).trans l.1,l.2⟩,f.le,
    (actual_spread tr bd x l).trans ?_⟩
  have y : 1 ≤ sizeR r B := (boundsR _ _).1
  refine (mul_le_mul_of_nonneg_left (small_dist P _ _ _ tr.old j) (by linarith)).trans (paid.trans ?_)
  linarith [allowance_pos (zero_lt_one.trans_le tr.old)]

end
end CoulombR3.Section3.VelocityTest
