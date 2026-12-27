import NewtonI.Spread.Offer

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


variable {b u₁ u₂ v₁ v₂ : ℝ} {i j l p : ℕ} {u' v' : ℝ≥0∞}

/-- Bounds with an explicit integral degree, including all constants in the budget. -/
structure Bound (b u : ℝ) (i : ℕ) : Prop where
  large : 2 ≤ b
  le : |u| ≤ b^i

structure Charge (b : ℝ) (u : ℝ≥0∞) (i : ℕ) : Prop where
  large : 2 ≤ b
  le : u ≤ ENNReal.ofReal b ^ i

lemma Bound.fixed (h : 2 ≤ b) (q : |u₁| ≤ b) : Bound b u₁ 1 := ⟨h,by simpa using q⟩
lemma Bound.small (h : 2 ≤ b) (q : |u₁| ≤ 2) : Bound b u₁ 1 := .fixed h (q.trans h)
lemma Bound.base (h : 2 ≤ b) : Bound b b 1 := .fixed h (abs_of_nonneg (by linarith)).le

lemma Bound.weak (h : Bound b u₁ i) (a : i ≤ j) : Bound b u₁ j :=
  ⟨h.large,h.le.trans (pow_le_pow_right₀ (one_le_two.trans h.large) a)⟩
lemma Bound.mul (h : Bound b u₁ i) (g : Bound b u₂ j) : Bound b (u₁*u₂) (i+j) :=
  ⟨h.large,by rw [abs_mul,pow_add];exact mul_le_mul h.le g.le (abs_nonneg _) ((abs_nonneg _).trans h.le)⟩
lemma Bound.add (h : Bound b u₁ i) (g : Bound b u₂ j) : Bound b (u₁+u₂) (max i j+1) := by
  refine ⟨h.large,(abs_add_le ..).trans ?_⟩
  rw [pow_succ]
  refine (add_le_add (h.weak (le_max_left i j)).le (g.weak (le_max_right i j)).le).trans ?_
  rw [←mul_two]
  exact mul_le_mul_of_nonneg_left h.large ((abs_nonneg _).trans (h.weak (le_max_left i j)).le)
lemma Bound.maximum (h : Bound b u₁ i) (g : Bound b u₂ j) : Bound b (max u₁ u₂) (max i j) := by
  rcases le_total u₁ u₂ with x|x
  · rw [max_eq_right x];exact g.weak (le_max_right ..)
  rw [max_eq_left x];exact h.weak (le_max_left ..)
lemma Bound.pow (h : Bound b u₁ i) (k : ℕ) : Bound b (u₁^k) (i*k) :=
  ⟨h.large,by rw [abs_pow,pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) h.le k⟩
lemma Bound.div (h : Bound b u₁ i) (g : Bound b u₂⁻¹ j) : Bound b (u₁/u₂) (i+j) := by
  rw [div_eq_mul_inv];exact h.mul g
lemma Bound.pay (h : Bound b u₁ i) : Charge b (ENNReal.ofReal u₁) i := by
  have a := zero_le_two.trans h.large
  exact ⟨h.large,(ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h.le)).trans_eq
    (ENNReal.ofReal_pow a i)⟩

lemma Charge.weak (h : Charge b u' i) (a : i ≤ j) : Charge b u' j :=
  ⟨h.large,h.le.trans (pow_le_pow_right₀ (by
    rw [ENNReal.one_le_ofReal];exact one_le_two.trans h.large) a)⟩
lemma Charge.mul (h : Charge b u' i) (g : Charge b v' j) : Charge b (u'*v') (i+j) :=
  ⟨h.large,by rw [pow_add];exact mul_le_mul' h.le g.le⟩
lemma Charge.pow (h : Charge b u' i) (k : ℕ) : Charge b (u'^k) (i*k) :=
  ⟨h.large,by rw [pow_mul];exact pow_le_pow_left' h.le k⟩
lemma Charge.number (h : 2 ≤ b) (e : (k:ℝ) ≤ b) : Charge b (k:ℝ≥0∞) 1 := by
  simpa using (Bound.fixed h (show |(k:ℝ)| ≤ b by rwa [abs_of_nonneg (by positivity)])).pay
lemma Charge.sum {I₁ : Type} {s : Finset I₁} {f : I₁ → ℝ≥0∞} (h : 2 ≤ b) (e : (s.card:ℝ) ≤ b)
    (g : ∀ y ∈ s, Charge b (f y) i) : Charge b (∑ y ∈ s, f y) (1+i) := by
  refine ⟨h, (Finset.sum_le_sum (fun y hy => (g y hy).le)).trans ?_⟩
  rw [Finset.sum_const,nsmul_eq_mul,pow_add]
  exact mul_le_mul' (number h e).le le_rfl


end
end NewtonI.Spread
