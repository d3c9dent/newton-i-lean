import CoulombR3.Section3.AnchorSlow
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

def margin (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) :=
  2*(1+normalFee B U bM+slowFee B U)

def weightExtra (r : Coordinates.Range) (N : ℝ) (slow : Bool) :=
  if slow then penalty r N else 1

lemma weight_one (r : Coordinates.Range) (p : 1 ≤ N) (k : Bool) :
    1 ≤ weightExtra r N k := by unfold weightExtra; split; exact penalty_one r p;exact le_rfl
lemma margin_nn (B : ExtendedBackground) (U : Pins.Calibration) (bm : 0 ≤ bM) :
    1 ≤ margin B U bM := by
  unfold margin
  linarith [normalFee_nn B U bm,slowFee_nn B U]

def actualPair (P : GroupSystem n) (e : LocalEdge P) (t : ℝ) : Pair :=
  (actual P e.left t,actual P e.right t)

lemma free (ht : t ∈ Icc (-B.Tbar) P.t₁) (fit : P.t₁ ≤ B.T)
    (x : Pair) (s : ℝ) (R : ℝ) (e : LocalEdge P) :
    ‖follow B n R s x t - actualPair P e t‖ ≤
      2 * ‖run B n R s x (pin t) - recorded P e.left e.right (pin t)‖ := by
  have l : -1 ≤ t := by linarith [ht.1,B.hTbar_le,B.hT_le_one]
  rw [follow_at (ht.2.trans fit),actualPair,actual,actual,Prod.mk_sub_mk,←cast_sub,←cast_sub]
  let y := run B n R s x (pin t) - recorded P e.left e.right (pin t)
  exact max_le ((cast_one l y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (by norm_num)))
    ((cast_one l y.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (by norm_num)))

def ModeOK (s bM ν : ℝ) (F : PulseProfile P e.left e.right) (x : Pair) (slow : Bool) :=
  if slow then s = 0 ∧ F.Q ≤ slowScale P.N ν
  else |s-F.tau| ≤ bM*F.h ∧ sep x = sep (recorded P e.left e.right s)

include good bm size profile pr ok num small₁ small₂ hs bd start in
theorem anchor_pair (hn : 3 ≤ n) {mode : Bool} (k : ModeOK (e:=e) s bM r.p.nu G₁ x mode) :
    let Z := follow B n (sourceCap B r U) s x
    (∀ t ∈ Kick.span B, ‖Z t‖ ≤ phaseCap B (sourceCap B r U)) ∧
    ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖Z t - actualPair P e t‖ ≤
      margin B U bM * weightExtra r n mode * primary n := by
  intro Z
  have ph := physical pr.first
  have h := (prefix_info pr.first).2.2.2
  have l := zero_lt_one.trans_le good.pn
  have p : 0 < primary n := Rp _ l
  have u := slowFee_nn B U
  have y := normalFee_nn B U bm
  have m := penalty_one r good.pn
  constructor
  · have t := initial_safe size profile good hs bd start
      (by unfold ModeOK at k;split at k;exact .inr k.2;exact .inl k.2)
    exact fun _ ht => bounded_follow t (Icc_subset_Icc_right h hs) ht
  intro t ht
  have d : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 ph.nn⟩
  refine (free ht h x s _ e).trans ?_
  unfold ModeOK at k
  unfold margin weightExtra
  split at k
  next eq =>
    rw [ite_eq_left eq]
    have v := slow_pair pr ok num size profile good small₁ small₂ hs k.2 bd start hn _ d
    linarith only [v,le_mul_of_one_le_left p.le m,
      mul_nonneg (mul_nonneg y (zero_le_one.trans m)) p.le]
  next eq =>
    rw [ite_eq_right eq]
    have v := (ordinary pr ok num size profile good bm small₁ small₂ hs k.1 bd start k.2 hn _ d).2
    linarith only [v,mul_nonneg u p.le]

end
end CoulombR3.Section3.Anchor
