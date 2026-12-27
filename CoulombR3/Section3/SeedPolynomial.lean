import CoulombR3.Section3.SeedCancel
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

lemma Route.Compatible.polynomial (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc) (ap : 0 < A)
    (bound : (n:ℝ)^(-2:ℝ) ≤ base r (a.J.map H.hom) (Section3.total B A (labels hn hc))) :
    amplification r B A ε (labels hn hc) (a.J.map H.hom) H *
      (∏ j ∈ omitted a.q, weights B A hn hc j) ≤ inflate r H ε r.g 2 := by
  have h := vc.1
  have e := (physical h.phys.first).size
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have z : 0 ≤ r.ζ := by linarith [r.hz,r.p.hlam_pos]
  have c := (FirstEquality.lemma_3_13_chordfactor h vc.2.1).2
  rw [e] at c
  rw [weight_id ap h] at bound
  have sl : ((omitted a.q).card:ℝ) ≤ r.g := by
    have b := a.small
    exact_mod_cast (Nat.le_add_right ..).trans b.le
  have d : (n:ℝ)^(r.α*(delta a.q a.J a.F)) ≤ (n:ℝ)^(r.α*r.g) :=
    Real.rpow_le_rpow_of_exponent_le p
      (mul_le_mul_of_nonneg_left (by exact_mod_cast a.scant.le) r.ha.le)
  have t := c.trans (Real.rpow_le_rpow_of_exponent_le p (mul_le_mul_of_nonneg_left sl z))
  rw [vc.form ap,inflate_eq (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) t (by positivity) bound) (by positivity)) ?_
  rw [Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)),div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d (by positivity)) (by positivity)

end
end CoulombR3.Section3.Specification
