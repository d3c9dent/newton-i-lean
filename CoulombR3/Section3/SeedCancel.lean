import CoulombR3.Section3.SeedRatio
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

lemma inflate_pos (hn : 0 < (n:ℝ)) (r : Coordinates.Range) (H : Full n) (ε : ℝ) (g : ℕ) (e : ℝ) :
    0 < inflate r H ε g e := by unfold inflate; positivity

lemma inflate_eq (p : 0 < (n:ℝ)) :
    inflate r H ε g x = 2 * 40^H.edgeSet.ncard * (n:ℝ)^ε * (n:ℝ)^(r.α*g) *
      ((n:ℝ)^(r.ζ*g) * (n:ℝ)^x) := by
  unfold inflate
  rw [add_mul,Real.rpow_add p,Real.rpow_add p,Real.rpow_add p]
  ring

lemma inv_nn (q : Branch H) (J : H.coe.Subgraph) (B : ExtendedBackground) (A : ℝ)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    0 ≤ inverseTree q J (weights B A hn hc) :=
  Finset.prod_nonneg fun _ _ => inv_nonneg.mpr measureReal_nonneg

namespace Route.Compatible
variable (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc) (ap : 0 < A)
include vc ap

theorem cancel :
    let w := weights B A hn hc
    amplification r B A ε (labels hn hc) (a.J.map H.hom) H *
      (∏ j ∈ omitted a.q, w j) ≤
      inflate r H ε (delta a.q a.J a.F) 0 * inverseTree a.q a.J w := by
  intro w
  have h := vc.1
  have e := (physical h.phys.first).size
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have c := FirstEquality.lemma_3_13_cancelA ap (J:=a.J) (ξ:=a.ξ) (cut:=a.cut) h vc.2.1
  rw [e] at c
  let L := extra a.q a.J
  have eq : Reduction.edges H \ (retained H a.q.tree ∪ Reduction.edges (a.J.map H.hom)) = L := by
    ext; simp [L,extra,omitted];tauto
  dsimp only at c
  rw [eq] at c
  have z : 0 ≤ r.ζ := by linarith [r.hz,r.p.hlam_pos]
  have t : (∏ j ∈ L, min (w j) ((n:ℝ)^r.ζ)) ≤ (n:ℝ)^(r.ζ*(delta a.q a.J a.F)) := by
    refine (Finset.prod_le_prod₀ (s:=L) (fun j _ => le_min (positive_request ap h j).le (by positivity))
      (fun j _ => min_le_right (w j) ((n:ℝ)^r.ζ))).trans ?_
    rw [Finset.prod_const,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le p (mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_add_right ..) z)
  rw [vc.form ap,inflate_eq (by positivity),Real.rpow_zero,mul_one,mul_assoc _ _ (inverseTree ..)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact c.le.trans (mul_le_mul_of_nonneg_right t (inv_nn ..))
end Route.Compatible

end
end CoulombR3.Section3.Specification
