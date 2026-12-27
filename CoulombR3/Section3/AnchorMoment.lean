import CoulombR3.Section3.AnchorRadius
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

def spacing (U : Pins.Calibration) (bM : ℝ) := (1+bM)/U.c

include profile in
lemma spaced (bm : 0 ≤ bM) (near : |s-G₁.tau| ≤ bM*G₁.h)
    (ht : t ∈ Icc 0 P.t₁) :
    G₁.Q * |t-s| ≤ spacing U bM * ‖sep (recorded P e.left e.right t)‖ := by
  have p := G₁.p_pos
  have l := G₁.hQ
  have u := (G₁.hr t ht).1
  rw [profile.2.1] at u
  change G₁.Q * |t-s| ≤ spacing U bM * P.r e.left e.right t
  have a := mul_le_mul_of_nonneg_left
    ((abs_sub_le t G₁.tau s).trans (add_le_add le_rfl ((abs_sub_comm ..).le.trans near))) l.le
  have v : G₁.Q * (bM*G₁.h) = bM*G₁.p := by unfold PulseProfile.h;field_simp
  rw [mul_add,v] at a
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (show 0 ≤ spacing U bM from
    div_nonneg (by positivity) U.hc.le))
  rw [← mul_assoc,spacing,div_mul_cancel₀ _ U.hc.ne']
  change _ ≤ (1+bM)*(G₁.p+G₁.Q*|t-G₁.tau|)
  linarith only [a,p,mul_nonneg bm (mul_nonneg l.le (abs_nonneg (t-G₁.tau)))]

include profile fit in
lemma curve_slow (p : 1 ≤ P.N) (slow : G₁.Q ≤ slowScale P.N r.p.nu)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    (∫ w in uIcc s t, curve B e w) ≤ priceSlow B U * P.N^(3*r.p.nu) := by
  have v := curve_cost (g:=fun _ => 1) fit G₁.h0 e continuousOn_const
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) hs ht
  simp only [one_mul] at v
  refine (v.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mass_slow profile slow) (by norm_num)))).trans ?_
  have x := le_mul_of_one_le_right B.hL0 (Real.one_le_rpow p
    (show 0 ≤ 3*r.p.nu by positivity [r.p.hnu_pos]))
  unfold priceSlow
  linarith only [x]

def primary (N : ℝ) := Restoration.R (2*mu₁) N
def secondary (N : ℝ) := Restoration.R (4*mu₁) N

def normalFee (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) :=
  Coordinates.gain (firstCost B U bM) * (2+B.L0)
def slowFee (B : ExtendedBackground) (U : Pins.Calibration) :=
  Restoration.multiplier (firstCost B U 0) * (1+priceSlow B U) * 3

lemma normalFee_nn (B : ExtendedBackground) (U : Pins.Calibration) (bm : 0 ≤ bM) :
    0 ≤ normalFee B U bM := by
  have u := first_nn B U bm
  unfold normalFee Coordinates.gain;positivity [B.hL0]

lemma priceSlow_nn (B : ExtendedBackground) (U : Pins.Calibration) : 0 ≤ priceSlow B U :=
  by unfold priceSlow;positivity [B.hL0,U.hc,U.ht]
lemma slowFee_nn (B : ExtendedBackground) (U : Pins.Calibration) :
    0 ≤ slowFee B U := by
  have c := first_nn B U le_rfl
  have u := priceSlow_nn B U
  unfold slowFee Restoration.multiplier;positivity

end
end CoulombR3.Section3.Anchor
