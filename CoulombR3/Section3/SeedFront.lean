import CoulombR3.Section3.SeedBudget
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

theorem front_bound (h : Constants D₁ r B Z A k (b+1) K) (a : Route r H)
    (p : 3 ≤ (n:ℝ)) (e : Soft r B A θ n)
    (s : (m:ℝ≥0∞) ≤ D₁^Fintype.card H.verts * power n θ) (ε : ℝ) (g : ℕ) (x : ℝ) :
    m * ENNReal.ofReal (inflate r H ε g x) * factor r B Z A k (b+1) a.q a.mode ≤
      (D₁^lead r * ENNReal.ofReal (n:ℝ)⁻¹)^Fintype.card H.verts * power n (tally a ε θ g x) := by
  let l := Fintype.card H.verts
  have pn : 0 < (n:ℝ) := by linarith
  have t : (40:ℝ≥0∞)^H.edgeSet.ncard ≤ D₁^((r.g+1)*l) := h.up h.mult a.sparsity
  have w : (2:ℝ≥0∞) ≤ D₁^l := (show (2:ℝ≥0∞) ≤ 40 by norm_num).trans
    (h.mult.trans (le_self_pow₀ h.one a.order_pos.ne'))
  have t' : TreeVolume.cap B ^ l * Price r B Z k (b+1) ≤ D₁^l * D₁^l :=
    mul_le_mul' (pow_le_pow_left' h.init _) (h.chart.trans (le_self_pow₀ h.one a.order_pos.ne'))
  rw [inflate,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,FirstEquality.factor,expense]
  have l₀ := (size_tree a.tree).1
  rw [←Set.fintypeCard_eq_ncard] at l₀
  refine (mul_le_mul' (mul_le_mul' s (mul_le_mul' (mul_le_mul' w t) le_rfl))
    (mul_le_mul' t' (mul_le_mul' le_rfl (e a)))).trans ?_
  rw [spend_one pn _ _ l₀,tally,power_plus pn (_+_) (1+_),power_plus pn θ (ε+_+x),power_plus pn 1,
    mul_pow,←pow_mul,lead,FirstEquality.advance,show r.g+3+2 = r.g+1+1+1+1+1 by omega]
  unfold FirstEquality.power l
  simp only [add_mul,one_mul,pow_add]
  exact le_of_eq (by ring)

end
end CoulombR3.Section3.Specification
