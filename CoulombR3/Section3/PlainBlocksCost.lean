import CoulombR3.Section3.PlainConstants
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

def extraCount (r : Coordinates.Range) := 3*r.g+2

lemma prob_value {T : Type} [Fintype T] (D : SimpleGraph T) (m : ℕ) (L : ℝ) :
    Counting.prob D m L = ((feasible D m L).card:ℝ) / (m:ℝ)^Fintype.card D.edgeSet := by
  unfold Counting.prob Tags
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem boxes_eq (r : Coordinates.Range) (B : ExtendedBackground)
    (A L : ℝ) (q : Branch H) (j : ℕ) :
    boxes r B A L q j =
      (rootMax r B * (ENNReal.ofReal (freeFee (minR r B) (sizeR r B) B.T A) ^
        Fintype.card (Ed q) * unitFee r B A ^ j)) *
      ((blockCount n:ℝ≥0∞)^j * ENNReal.ofReal (prob q.tree (blockCount n) L)) := by
  have p : 0 ≤ freeFee (minR r B) (sizeR r B) B.T A := zero_le_one.trans (le_max_left ..)
  have h : 0 ≤ ceiling r B A := zero_le_one.trans (le_max_left ..)
  unfold boxes blockBill unitFee
  rw [prob_value]
  let m := blockCount n
  let l := Fintype.card (Ed q)
  let u := (feasible q.tree m L).card
  let c := freeFee (minR r B) (sizeR r B) B.T A
  let z := ceiling r B A
  have eq : (u:ℝ)*((c/m)^l * ((m:ℝ)*z)^j) = c^l*z^j * (m^j * ((u:ℝ)/(m:ℝ)^l)) := by
    rw [div_pow,mul_pow]
    simp only [div_eq_mul_inv]; ring
  have v := congrArg ENNReal.ofReal eq
  have pc : 0 ≤ c := p
  have pz : 0 ≤ z := h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (show 0 ≤ c^l*z^j by positivity),ENNReal.ofReal_mul (show 0 ≤ c^l by positivity),
    ENNReal.ofReal_pow pc,ENNReal.ofReal_pow pz,
    ENNReal.ofReal_mul (show 0 ≤ (m:ℝ)^j by positivity),ENNReal.ofReal_pow (show 0 ≤ (m:ℝ) by positivity),ENNReal.ofReal_natCast] at v
  rw [← mul_assoc,v]
  rw [mul_comm _ (rootMax r B),←mul_assoc]

lemma box_cost (h : Constants D₁ r B Z A k b K) (a : Ticket r g H) (p : 3 ≤ (n:ℝ))
    (L : ℝ) :
    boxes r B A L a.q (3*r.g) ≤ D₁^(extraCount r * Fintype.card H.verts) *
      (power n (3*r.g:ℕ) * ENNReal.ofReal (prob a.q.tree (blockCount n) L)) := by
  rw [boxes_eq]
  refine mul_le_mul' ?_ (mul_le_mul' ?_ le_rfl)
  · have l := (size_tree a.tree).1
    rw [← Set.fintypeCard_eq_ncard] at l
    have le : 1+(Fintype.card (Ed a.q)+3*r.g) ≤ extraCount r * Fintype.card H.verts := by
      unfold extraCount
      rw [add_mul]
      have y := Nat.le_mul_of_pos_right (3*r.g) a.order_pos
      omega
    refine le_trans ?_ (pow_le_pow_right' h.one le)
    rw [pow_add,pow_one,pow_add]
    exact mul_le_mul' h.ball (mul_le_mul' (pow_le_pow_left' h.free _) (pow_le_pow_left' h.base _))
  have l : blockCount n ≤ n := Nat.ceil_le.mpr
    ((Real.log_le_sub_one_of_pos (by linarith : 0 < (n:ℝ))).trans (by linarith))
  rw [power,Real.rpow_natCast,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  exact pow_le_pow_left' (Nat.cast_le.mpr l) _

lemma bill_cost (h : Constants D₁ r B Z A k b K) (a : Ticket r g H)
    (r₀ M₀ : ℕ) :
    rateBill r B A K r₀ M₀ g H ≤ D₁^(extraCount r * Fintype.card H.verts) *
      power n (loss r r₀ M₀ g) := by
  rw [rateBill,←mul_assoc]
  unfold extraCount
  exact mul_le_mul' ((h.simple a).trans (pow_le_pow_right' h.one
    (Nat.mul_le_mul_right _ (by omega)))) le_rfl

end
end CoulombR3.Section3.FirstEquality
