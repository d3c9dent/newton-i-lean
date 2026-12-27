import CoulombR3.Section3.SeedTariffPay
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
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


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

def Soft (r : Coordinates.Range) (B : ExtendedBackground) (A θ : ℝ) (n : ℕ) :=
  ∀ {H : Full n} (a : Route r H),
    bridgeCost r B A n (coarse r H a.mode) ^ bridges a.q ≤
      power n (θ+12*coarse r H a.mode * bridges a.q)

theorem soft (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (hp : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, Soft r B A θ n := by
  let a := θ / (2*r.g+1)
  have ap : 0 < a := by unfold a; positivity
  let C := bridgeFee B.T B.Tbar (sizeR r B) A
  filter_upwards [Start.eventual_log_cost C (half_pos ap),
    Start.eventual_log_cost 1 (half_pos ap),eventually_ge_atTop 1] with n h u v
  rw [one_mul] at u
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast v
  have h₁ : C * Real.log n ^ 2 ≤ (n:ℝ)^a := by
    rw [sq,← mul_assoc]
    have l := mul_le_mul h u (Real.log_nonneg p) (by positivity)
    rwa [← Real.rpow_add (by linarith : 0 < (n:ℝ)),add_halves] at l
  intro H t
  let d := coarse r H t.mode
  have f : bridgeCost r B A n d ≤ power n (a + 12*d) := by
    apply ENNReal.ofReal_le_ofReal
    change C * Real.log n ^ 2 * (n:ℝ)^(12*d) ≤ _
    rw [Real.rpow_add (by linarith : 0 < (n:ℝ))]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  refine (pow_le_pow_left' f _).trans ?_
  rw [←power_times]
  apply power_le p
  rw [add_mul]
  apply add_le_add_left
  exact (mul_le_mul_of_nonneg_left
    (show (bridges t.q:ℝ) ≤ 2*r.g+1 by exact_mod_cast t.bridges.trans (Nat.le_succ _)) ap.le).trans_eq
      (div_mul_cancel₀ θ (by positivity : (2*(r.g:ℝ)+1) ≠ 0))

def fixedPower (ε θ : ℝ) := ε-7*θ
def blockPower (r : Coordinates.Range) (ε θ : ℝ) :=
  θ+(ε+(r.α+r.ζ)*r.g+2)+(1+(θ+48*r.p.lam*r.g))+(3*r.g:ℕ)
def tally (a : Route r H) (ε θ : ℝ) (g : ℕ) (e : ℝ) :=
  θ+(ε+(r.α+r.ζ)*g+e)+(1+(θ+12*coarse r H a.mode * bridges a.q))

lemma charged_bridges (a : Route r H) :
    12*coarse r H a.mode * bridges a.q ≤ 48*r.p.lam*r.g := by
  have b : (bridges a.q:ℝ) ≤ 2*r.g := by exact_mod_cast a.bridges
  have z := r.p.hlam_pos
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (coarse_bounds r H a.mode).2 (by norm_num : (0:ℝ) ≤ 12))
    (Nat.cast_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
  ring

end
end CoulombR3.Section3.Specification
