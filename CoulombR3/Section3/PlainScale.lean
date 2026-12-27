import CoulombR3.Section3.PlainSummation
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}

variable {a : Ticket r g H}

open Counting
variable {C Y Z₁ z c W : ℝ} {l : ℕ}
attribute [local irreducible] choices Ticket.overhead sizeConst

variable {D₁ : ℝ≥0∞}
attribute [local irreducible] Coordinates.Range.g

def power (n : ℕ) (s : ℝ) := ENNReal.ofReal ((n:ℝ)^s)
lemma power_nn (n : ℕ) (x : ℝ) : 0 ≤ (n:ℝ)^x := by positivity

lemma power_le (hn : 1 ≤ (n:ℝ)) {x y : ℝ} (h : x ≤ y) : power n x ≤ power n y :=
  ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn h)
lemma power_one : power n 1 = n := by simp [power]
lemma power_zero : power n 0 = 1 := by simp [power]
lemma power_plus (hn : 0 < (n:ℝ)) (x y : ℝ) :
    power n (x+y) = power n x * power n y := by
  rw [power,power,power,Real.rpow_add hn,ENNReal.ofReal_mul (by positivity)]
lemma power_times (n : ℕ) (x : ℝ) (i : ℕ) :
    power n (x*i) = (power n x)^i := by
  rw [power,power,Real.rpow_mul (by positivity),Real.rpow_natCast,ENNReal.ofReal_pow (by positivity)]

lemma top_pos (r : Coordinates.Range) : 0 < Restoration.top r := by
  unfold Restoration.top
  positivity [r.p.hnu_pos]

lemma plain_bridge (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, bridgeCost r B A n (Restoration.top r) ≤
      power n (13*Restoration.top r) := by
  let a := Restoration.top r
  have ap : 0 < a := top_pos r
  let C := bridgeFee B.T B.Tbar (sizeR r B) A
  filter_upwards [Start.eventual_log_cost C (half_pos ap),
    Start.eventual_log_cost 1 (half_pos ap),eventually_ge_atTop 1] with n h u v
  rw [one_mul] at u
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast v
  have h₁ : C * Real.log n ^ 2 ≤ (n:ℝ)^a := by
    rw [sq,← mul_assoc]
    have l := mul_le_mul h u (Real.log_nonneg p) (by positivity)
    rwa [← Real.rpow_add (by linarith : 0 < (n:ℝ)),add_halves] at l
  apply ENNReal.ofReal_le_ofReal
  change C * Real.log n ^ 2 * (n:ℝ)^(12*a) ≤ (n:ℝ)^(13*a)
  rw [show 13*a = a+12*a by ring,Real.rpow_add (by linarith : 0 < (n:ℝ))]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

def extra (r : Coordinates.Range) (g : ℕ) := if g = 0 then (0:ℝ) else 24*r.p.lam*r.g

theorem bridge_le (a : Ticket r g H) (nn : 1 ≤ (n:ℝ))
    (h : bridgeCost r B A n (Restoration.top r) ≤ power n (13*Restoration.top r)) :
    bridgeCost r B A n (coarse r H .plain) ^ bridges a.q ≤ power n (extra r g) := by
  rw [show coarse r H .plain = Restoration.top r by simp [coarse,Given]]
  refine (pow_le_pow_left' h _).trans ?_
  rw [← power_times]
  apply power_le nn
  unfold extra
  split
  next h => simp [a.none h]
  have v : (bridges a.q:ℝ) ≤ 2*r.g := by exact_mod_cast a.bridges
  have l : 13*Restoration.top r*2 ≤ 24*r.p.lam := by
    unfold Restoration.top; linarith [r.p.hnu_lt,r.p.hlam_pos]
  refine (mul_le_mul_of_nonneg_left v (show 0 ≤ 13*Restoration.top r by
    positivity [top_pos r])).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right l (by positivity)

end
end CoulombR3.Section3.FirstEquality
