import CoulombR3.Section3.AnchorCalm
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {Z₁ Z₂ : ℝ → Pair} {I₁ : Set ℝ} {z₁ : R3} {Δ : ℝ}

variable (pr : r.Prefixes B A P) (ok : VelocityTest.Scale r B A P)
    (num : Spread.Numbers r θ η)

variable (size : P.N = n) (profile : U.fits e G₁) (fit : P.t₁ ≤ B.T)

variable (good : Calm r B U bM n) (bm : 0 ≤ bM)
   (small₁ : IsSmall P B A e.left e.right) (small₂ : IsSmall P B A e.right e.left)
   (hs : s ∈ Icc 0 P.t₁) (near : |s-G₁.tau| ≤ bM*G₁.h)
   (slow : G₁.Q ≤ slowScale P.N r.p.nu)
   (bd : ‖recorded P e.left e.right s‖ ≤ sizeR r B)
   (start : ‖x - recorded P e.left e.right s‖ ≤ primary n)
   (common : sep x = sep (recorded P e.left e.right s))

include good profile size slow in
lemma ample (ht : t ∈ Icc 0 P.t₁) : 4*(primary n + slowFee B U * penalty r n * primary n) <
    ‖sep (recorded P e.left e.right t)‖ := by
  have m := radius_slow profile slow ht
  rw [size,mul_comm] at m
  exact lt_of_mul_lt_mul_right (good.low.trans_le m) U.ht.le

include good profile size start bd hs in
lemma initial_safe (type₁ : sep x = sep (recorded P e.left e.right s) ∨
    G₁.Q ≤ slowScale P.N r.p.nu) : Init n (sourceCap B r U) x := by
  have pn := zero_lt_one.trans_le good.pn
  have q : 0 < ‖sep (recorded P e.left e.right s)‖ := G₁.hsep _ hs
  have d : ‖sep (recorded P e.left e.right s)‖ / 2 ≤ ‖sep x‖ := by
    rcases type₁ with eq|l
    · rw [eq];linarith
    have h := ample size profile good l hs
    have nn := mul_nonneg (mul_nonneg (slowFee_nn B U) (zero_le_one.trans (penalty_one r good.pn)))
      (show 0 ≤ primary n from (Rp _ pn).le)
    have u := (pos_dist ..).trans start
    rw [norm_sub_rev] at u
    linarith [sep_dist (recorded P e.left e.right s) x,
      norm_le_norm_sub_add (sep (recorded P e.left e.right s)) (sep x)]
  have u : 0 < ‖sep x‖ := (half_pos q).trans_le d
  refine ⟨pn,source_one ..,?_,u,?_⟩
  · unfold sourceCap
    linarith [norm_le_norm_sub_add x (recorded P e.left e.right s),U.ht,good.small]
  have l := pot_bound profile hs
  rw [size] at l
  have h := mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos q) d) (inv_nonneg.mpr pn.le)
  rw [inv_div,div_eq_mul_inv] at h
  unfold sourceCap
  linarith [size_one r B]

include good bm size profile near in
lemma fast_room (ht : t ∈ Icc 0 P.t₁) :
    4*(normalFee B U bM * primary n * |t-s|) < ‖sep (recorded P e.left e.right t)‖ := by
  have f := spaced profile bm near ht
  have p := min_scale profile (by rw [size];exact good.pn)
  rw [size] at p
  have y := good.space.trans_le p
  have nn := mul_nonneg (normalFee_nn B U bm)
    (show 0 ≤ primary n from (Rp _ (zero_lt_one.trans_le good.pn)).le)
  by_cases h : t = s
  · rw [h,sub_self,abs_zero,mul_zero,mul_zero]
    exact G₁.hsep _ (h ▸ ht)
  have j := mul_lt_mul_of_pos_right y (abs_pos.mpr (sub_ne_zero.mpr h))
  have l : 0 < spacing U bM := div_pos (by positivity) U.hc
  apply lt_of_mul_lt_mul_left _ l.le
  linarith only [j,f]

end
end CoulombR3.Section3.Anchor
