import CoulombR3.Section3.SeedPolynomial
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

def contribution (r : Coordinates.Range) (B : ExtendedBackground) (A ε : ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (D H : Full n) (T : Set (Pins.Times n)) (b₂ : ℝ≥0∞) :=
  ENNReal.ofReal (amplification r B A ε (labels hn hc) D H) * min b₂ 1 *
    Pins.timeProduct (clocks B A hn hc) H T

def rawCost (q : Branch H) (J : H.coe.Subgraph) (B : ExtendedBackground) (A : ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (T : Set (Pins.Times n)) (b₂ : ℝ≥0∞)
    (v : TreeVolume.Times q) :=
  ENNReal.ofReal (inverseTree q J (weights B A hn hc)) * min b₂ 1 *
    omittedIntegral q (clocks B A hn hc) T v

def Heavy (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (D : Full n) :=
  (n:ℝ)^(-2:ℝ) ≤ base r D (Section3.total B A (labels hn hc))

lemma Heavy.nn (f : Heavy r B A hn hc D) :
    0 ≤ base r D (Section3.total B A (labels hn hc)) :=
  (by positivity : (0:ℝ) ≤ (n:ℝ)^(-2:ℝ)).trans f

theorem fixed_charge (ap : 0 < A) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (bound : Heavy r B A hn hc (a.J.map H.hom))
    (eq : τ (history P 0) = P.t₁) (m : MeasurableSet T) :
    contribution r B A ε hn hc (a.J.map H.hom) H T b₂ ≤
      ENNReal.ofReal (inflate r H ε (delta a.q a.J a.F) 0) *
        ∫⁻ v, rawCost a.q a.J B A hn hc T b₂ v ∂Measure.pi (omega B A τ a.turn (history P 0)) := by
  have fin := clocks_finite vc.1
  have p : ∀ j, clocks B A hn hc j univ ≠ 0 := by
    intro j e
    have f : 0 < (clocks B A hn hc j univ).toReal := positive_request ap vc.1 j
    simp [e] at f
  have h := ENNReal.ofReal_le_ofReal (vc.cancel ap)
  rw [ENNReal.ofReal_mul (amplify_nn bound.nn),ENNReal.ofReal_prod_of_nonneg (f:=weights B A hn hc)
    (fun _ _ => measureReal_nonneg),ENNReal.ofReal_mul (inflate_pos
      (n:=n) (by exact_mod_cast (show 0 < n by omega)) r H ε (delta a.q a.J a.F) 0).le] at h
  have e : (∏ j ∈ omitted a.q, clocks B A hn hc j univ) =
      ∏ j ∈ omitted a.q, ENNReal.ofReal (weights B A hn hc j) :=
    Finset.prod_congr rfl (fun j _ => (ENNReal.ofReal_toReal (measure_ne_top (clocks B A hn hc j) univ)).symm)
  unfold contribution rawCost
  rw [joint_projection a.span _ p m,orient_time vc.1 eq a.turn,e,lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt ((min_le_right ..).trans_lt ENNReal.one_lt_top)))]
  rw [←mul_assoc, mul_right_comm _ (min b₂ 1),←mul_assoc,←mul_assoc]
  exact mul_le_mul' (mul_le_mul' h le_rfl) le_rfl

end
end CoulombR3.Section3.Specification
