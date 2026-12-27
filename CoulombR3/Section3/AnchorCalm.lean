import CoulombR3.Section3.AnchorMoment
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

lemma pay {a b : ℝ} (small : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^a < (n:ℝ)^b := by
  filter_upwards [pay_constant small (C+1),eventually_ge_atTop 1] with n h u
  have p : 0 < (n:ℝ) := by exact_mod_cast u
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (by positivity)) h

def penalty (r : Coordinates.Range) (N : ℝ) := N^(3*r.p.nu)
lemma penalty_one (r : Coordinates.Range) (p : 1 ≤ N) : 1 ≤ penalty r N :=
  Real.one_le_rpow p (by positivity [r.p.hnu_pos])

structure Calm (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (n : ℕ) : Prop where
  pn : 1 ≤ (n:ℝ)
  small : primary n ≤ 1
  rem : due r n ≤ primary n
  space : 4*(normalFee B U bM * primary n) * spacing U bM < (n:ℝ)^(-(1/3:ℝ))
  low : 4*(primary n + slowFee B U * penalty r n * primary n)*U.Θ < slowLow r n

include num in
lemma nu : 10*r.p.nu < mu₁ := by
  linarith [num.funds.1,r.hα,mu₁_pos]

include num in
lemma calm (B : ExtendedBackground) (U : Pins.Calibration) (bM : ℝ) :
    ∀ᶠ n : ℕ in atTop, Calm r B U bM n := by
  have u := nu num
  filter_upwards [eventually_ge_atTop 1,
    pay_constant (by linarith [mu₁_pos] : -(1/2:ℝ)+mu₁ < -(1/2)+2*mu₁)
      (2*(1+1+2*bulkK0 r.β)),
    pay (by linarith [mu₁_small] : -(1/2:ℝ)+2*mu₁ < -(1/3))
      (4*normalFee B U bM*spacing U bM),
    pay (by linarith [mu₁_small] : 3*r.p.nu+(-(1/2:ℝ)+2*mu₁) < -(1/3)-2*r.p.nu)
      (4*(1+slowFee B U)*U.Θ)] with n h a b d
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast h
  have j := zero_lt_one.trans_le p
  refine ⟨p,Real.rpow_le_one_of_one_le_of_nonpos p (by linarith [mu₁_small]),
    by unfold due restFee primary Restoration.R;linarith only [a],
    by unfold primary Restoration.R;linarith only [b],?_⟩
  rw [Real.rpow_add j] at d
  have x := le_mul_of_one_le_left (Rp (2*mu₁) j).le (penalty_one r p)
  have v := mul_le_mul_of_nonneg_right x U.ht.le
  unfold primary slowLow penalty Restoration.R at *
  linarith only [d,v]

lemma due_nn (r : Coordinates.Range) (pn : 0 < (n:ℝ)) : 0 ≤ due r n :=
  by unfold due restFee Restoration.R;positivity

def sourceCap (B : ExtendedBackground) (r : Coordinates.Range) (U : Pins.Calibration) :=
  sizeR r B + 1 + 2 * U.Θ

lemma source_one (B : ExtendedBackground) (r : Coordinates.Range) (U : Pins.Calibration) :
    1 ≤ sourceCap B r U := by unfold sourceCap;linarith [size_one r B,U.ht]

end
end CoulombR3.Section3.Anchor
