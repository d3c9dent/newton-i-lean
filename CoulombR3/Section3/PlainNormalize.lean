import CoulombR3.Section3.PlainBlocksCost
import CoulombR3.Section3.PlainFront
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

def scaleC (r : Coordinates.Range) (D : ℝ≥0∞) :=
  D.toReal^(advance r+extraCount r)

lemma scaleC_pos (h : Constants D₁ r B Z A k b K) : 0 < scaleC r D₁ :=
  pow_pos (ENNReal.toReal_pos (zero_lt_one.trans_le h.one).ne' h.fin) _

lemma normalize (h : Constants D₁ r B Z A k b K) (p : 0 < (n:ℝ)) (l : ℕ) (Y M : ℝ)
    {u : ℝ} (_up : 0 ≤ u) :
    ((D₁^advance r * ENNReal.ofReal (n:ℝ)⁻¹)^l * power n Y) *
      (D₁^(extraCount r * l) * (power n M * ENNReal.ofReal u)) =
      ENNReal.ofReal ((scaleC r D₁/n)^l * ((n:ℝ)^(Y+M) * u)) := by
  rw [ENNReal.ofReal_mul (by positivity [scaleC_pos h]),ENNReal.ofReal_pow (by positivity [scaleC_pos h]),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)^(Y+M)),div_eq_mul_inv,
    ENNReal.ofReal_mul (scaleC_pos h).le,scaleC,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h.fin,pow_add,pow_mul D₁ (extraCount r)]
  change _ = _ * (power n (Y+M)*_)
  rw [power_plus p,mul_pow,mul_pow,mul_pow]
  ring

def exponent (r : Coordinates.Range) (r₀ M₀ g : ℕ) := front r g + loss r r₀ M₀ g
def highCost (r : Coordinates.Range) (g : ℕ) := front r g + (3*r.g:ℕ)

theorem tariff_le (h : Constants D₁ r B Z A k b K) (a : Ticket r g H) (p : 3 ≤ (n:ℝ))
    (e : bridgeCost r B A n (Restoration.top r) ≤ power n (13*Restoration.top r))
    (l : Fintype.card H.verts ≤ 101*blockCount n) (r₀ M₀ : ℕ) :
    a.tariff B Z A k b K r₀ M₀ ≤ ENNReal.ofReal
      (entryFee (scaleC r D₁) (exponent r r₀ M₀ g) (highCost r g) (massCap r Z k b)
        (blockCount n) (encode ⟨H,a⟩)) := by
  have np : 0 < (n:ℝ) := by linarith
  rw [Ticket.tariff,← mul_assoc,entryFee,ite_eq_left (show
    Fintype.card (encode ⟨H,a⟩).1 ≤ 101*blockCount n from l)]
  refine (mul_le_mul' (advance_cost h a p e) (min_le_min (bill_cost h a r₀ M₀)
    (box_cost h a p (massCap r Z k b)))).trans ?_
  let v := Counting.prob a.q.tree (blockCount n) (massCap r Z k b)
  change _ ≤ ENNReal.ofReal ((scaleC r D₁/n)^Fintype.card H.verts * min ((n:ℝ)^exponent r r₀ M₀ g) ((n:ℝ)^highCost r g*v))
  rcases le_total ((n:ℝ)^exponent r r₀ M₀ g) ((n:ℝ)^highCost r g*v) with j|j
  · rw [min_eq_left j]
    refine (mul_le_mul' le_rfl (min_le_left ..)).trans ?_
    have x := normalize h np (Fintype.card H.verts) (front r g) (loss r r₀ M₀ g)
      (zero_le_one : (0:ℝ) ≤ 1)
    rw [ENNReal.ofReal_one,mul_one,mul_one] at x
    exact x.le
  rw [min_eq_right j]
  exact (mul_le_mul' le_rfl (min_le_right ..)).trans
    (normalize h np _ (front r g) (3*r.g:ℕ) (u:=v) (prob_nonneg ..)).le

end
end CoulombR3.Section3.FirstEquality
