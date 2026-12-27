import CoulombR3.Section3.ChordRemove
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def gap (N : ℝ) := N^(-(1/100:ℝ))
def floorV (N : ℝ) := N^(-(1/1000:ℝ))
def thin (N : ℝ) := N^(-(48/100:ℝ))
def broad (N : ℝ) := N^(-(1/5:ℝ))
def delay (N : ℝ) := N^(-(36/100:ℝ))

lemma gap_sq (p : 0 < N) : gap N ^ 2 = N^(-(2/100:ℝ)) := by
  rw [gap,←Real.rpow_mul_natCast p.le];norm_num

lemma floor_sq (p : 0 < N) : floorV N ^ 2 = N^(-(2/1000:ℝ)) := by
  rw [floorV,←Real.rpow_mul_natCast p.le];norm_num

lemma deduct (p : 1 ≤ N) {a b : ℝ} (e : a-b ≤ -(1/1000:ℝ)) :
    (3*N^a)/N^b ≤ 3*floorV N := by
  rw [mul_div_assoc,←Real.rpow_sub (zero_lt_one.trans_le p)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le p e) (by norm_num)

structure Tight (B : ExtendedBackground) (L : RoughSpatialField) (n : ℕ) : Prop where
  pn : 1 ≤ (n:ℝ)
  fine : Fine L B (gap n)
  b : 3*broad n ≤ gap n ^ 2
  t : 3*thin n ≤ delay n

lemma tight (B : ExtendedBackground) (L : RoughSpatialField) :
    ∀ᶠ n in atTop, Tight B L n := by
  filter_upwards [eventually_ge_atTop 1,
    pay (by norm_num : -(2/100:ℝ) < -(1/100)) 2,
    pay (by norm_num : -(2/100:ℝ) < -(1/100)) (4 * Real.exp (max 1 L.lip * (B.T - -B.Tbar))^2),
    pay (by norm_num : -(1/5:ℝ) < -(2/100)) 3,
    pay (by norm_num : -(48/100:ℝ) < -(36/100)) 3] with n n₀ p q u v
  have c : 1 ≤ (n:ℝ) := by exact_mod_cast n₀
  refine ⟨c,?_,?_,v.le⟩
  · unfold Fine;rw [gap_sq (zero_lt_one.trans_le c)]; exact ⟨p.le,q.le⟩
  · rw [gap_sq (zero_lt_one.trans_le c)];exact u.le

lemma Tight.loss (t : Tight B L n) :
    ENNReal.ofReal (floorV n ^ 2) ≤ power n (-(1/1000)) ∧
    ENNReal.ofReal (gap n) ≤ power n (-(1/1000)) ∧
    ENNReal.ofReal (3*broad n / gap n ^ 2) ≤ 3 * power n (-(1/1000)) ∧
    ENNReal.ofReal (3*thin n / delay n) ≤ 3 * power n (-(1/1000)) := by
  have p := zero_lt_one.trans_le t.pn
  rw [floor_sq p,gap_sq p]
  refine ⟨ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le t.pn (by norm_num)),
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le t.pn (by norm_num)),?_,?_⟩
  · exact (ENNReal.ofReal_le_ofReal (deduct t.pn
      (by norm_num : -(1/5:ℝ) - -(2/100) ≤ -(1/1000)))).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)];norm_num; rfl)
  · exact (ENNReal.ofReal_le_ofReal (deduct t.pn
      (by norm_num : -(48/100:ℝ) - -(36/100) ≤ -(1/1000)))).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)];norm_num; rfl)
end Pivot

end
end CoulombR3.Section3.OneChord
