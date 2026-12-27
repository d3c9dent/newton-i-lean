import CoulombR3.Section3.SeedOutside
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

variable {z : PhasePoint} {a : Ed q → RoughPin} {Q : Set (Subtype (outside J) → RoughPin)}

theorem outsidepay (h : FirstEquality.Stable r B U A n)
    (co : Charges r B U bM ε d Z D₀ A k b n K)
    (tree : q.tree.IsTree) (held : Held tree J) (span : q.tree ≤ H.coe)
    (away : Away o x₀) (root : x₀ ∈ J.verts) (paid : Kept q F₀) (onJ : LocalUse J use)
    (c : 13*r.p.nu*r.g ≤ roughD0/2)
    (live : ∀ u ∈ Q, ∃ e : Evidence r B U bM ε d Z D₀ A k b (.specified J ξ cut)
      o x₀ F₀ use (attach tree x₀ J o a u) z s, Lit B A e.system J ∧
        ExteriorCheck J B A d e.system q (observedTimes (attach tree x₀ J o a u))) :
    exteriorFee r B U A (.specified J ξ cut) tree F₀ use root Q ≤
      exteriorRate r B A K H (delta q J F₀) := by
  by_cases m : 0 < (extra q J).card
  · have u : Conditional r B U bM ε d Z D₀ A k b ξ cut tree o x₀ F₀ use z s a Q := by
      intro v x
      obtain ⟨e,l,g⟩ := live v x
      exact ⟨e,outer_one tree held span l o g m⟩
    refine ((co (m:=.specified J ξ cut) (F₀:=F₀) (use:=use) away).2.1 J ξ cut tree root z s a Q u).2.trans
      (mul_le_mul' (pow_le_pow_left' (le_max_right ..) _)
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h.one ?_)))
    rw [Nat.cast_one,mul_one,save,ite_eq_right (show delta q J F₀ ≠ 0 from by unfold delta;omega)]
    linarith
  refine (measure_mono (subset_univ Q)).trans (exterior_small h tree span away root ?_)
  by_cases t : 0 < externalMarks J F₀
  · exact Or.inr (discount tree held away root paid onJ t)
  exact Or.inl (by unfold delta; omega)

end
end CoulombR3.Section3.Specification
