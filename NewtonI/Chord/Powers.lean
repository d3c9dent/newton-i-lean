import NewtonI.Chord.Remove

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

open CoulombR3.Section3.Anchor (pay)
namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {π₁ : Tariff} {l : ℕ} {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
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

structure Tight (B : Coarse.Kit) (L : RoughSpatialField) (n : ℕ) : Prop where
  pn : 1 ≤ (n:ℝ)
  fine : Fine L B (gap n)
  b : 3*broad n ≤ gap n ^ 2
  t : 3*thin n ≤ delay n

lemma tight (B : Coarse.Kit) (L : RoughSpatialField) :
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
end NewtonI.Chord

