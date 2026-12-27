import CoulombR3.Section3.SeedRegion
import CoulombR3.Section3.SeedMenu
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

variable {tree : q.tree.IsTree} {inside : x₀ ∈ J.verts}
    {C : ℝ} {L₀ : RoughSpatialField} {σ : Finset (Ed q)} {a₀ a₁ y₀ : H.verts}
    {data : RoughFieldData B.Tbar B.T}

variable {sub : (twig q J).IsTree} {root i₀ i₁ i₂ : J.verts} {G₁ : SimpleGraph J.verts}
    {p₀ : H.verts → RoughPin} {p₃ : J.verts → RoughPin} {z₀ : PhasePoint}
open Kick

variable {x : J.verts}

variable {ν : Ed q → Measure RoughPin} {ν₁ : H.verts → Measure RoughPin}
variable (held : Held tree J) (away : Away o root.val)

variable {f₁ : PinsIn q J → ℝ} {P₁ : Config (Core q J)}

def regionFee (r : Coordinates.Range) (B : ExtendedBackground) (C A : ℝ) (l : ℕ) :=
  (menuBound l:ℝ≥0∞) * (volume39 r B C * roughEdgeCost (ceiling r B A)^l)

lemma regionFee_fin (r : Coordinates.Range) (B : ExtendedBackground) (C A : ℝ) (l : ℕ) :
    regionFee r B C A l ≠ ⊤ := by
  have v := volume39_lt r B C
  have f := roughEdgeCost_finite (ceiling r B A)
  unfold regionFee; finiteness

lemma Route.inside_size {l : ℕ} (h : (a.J.map H.hom).edgeSet.ncard ≤ l) :
    Fintype.card a.J.verts ≤ l+1 := by
  rw [←Reduction.card_edges,mapped_edges,Finset.card_image_of_injective _ (embed_inj H),
    Reduction.card_edges] at h
  have p := a.twigs.card_edgeFinset
  have u := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (show twig a.q a.J ≤ a.J.coe
    from inf_le_left))
  rw [coe_edgeSet_ncard,← Set.fintypeCard_eq_ncard,(twig a.q a.J).card_edgeSet] at u
  omega

namespace Seat
variable (p₁ : Seat a)
def pins (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ) :=
  (internalFee a.J (laws r B U A a.q a.mode a.F p₁.use)).prod (volume : Measure PhasePoint)

def reduced (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ) :=
  (internalFee a.J (net r B U A a.q a.mode a.F p₁.use)).prod (volume : Measure PhasePoint)

lemma payment (law : UniformFees r B U A n) (pn : 0 < (n:ℝ)) :
    p₁.pins B U A =
    ENNReal.ofReal ((n:ℝ)^(13*r.p.nu*taxCount a.F a.q p₁.use
      (Subtype.val : Core a.q a.J → Ed a.q))) • p₁.reduced B U A := by
  unfold pins reduced internalFee
  rw [pay_subset pn r B U A law a.q a.mode a.F p₁.use
    (Subtype.val : Core a.q a.J → Ed a.q),Measure.prod_smul_left]

theorem tax (law : UniformFees r B U A n) (pn : 1 ≤ (n:ℝ)) :
    p₁.pins B U A ≤ power n (13*r.p.nu*r.g) • p₁.reduced B U A := by
  rw [p₁.payment law (zero_lt_one.trans_le pn)]
  apply Measure.le_iff.mpr
  intro E _
  simp only [smul_apply,smul_eq_mul]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le pn ?_)) le_rfl
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (local_tax ..)) (by have := r.p.hnu_pos; positivity)

/-- The local one-chord charge before multiplication by the internal inverse weights. -/
theorem localrough (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (solo : Solo r B A C data.field n) {l : ℕ} (small : Fintype.card a.J.verts ≤ l) :
    p₁.pins B U A (p₁.region B C data.field) ≤
      regionFee r B C A l * power n (13*r.p.nu*r.g-roughD0) := by
  let ν := net r B U A a.q a.mode a.F p₁.use
  let := net_fin panel.law a.q a.mode a.F p₁.use
  have h := shadow_cost (root:=a.entry) (sub:=a.twigs) a.held a.away p₁.clock_meas data
    solo ν (assign_ok _ _ panel.law _ _ _)
  have p : 1 ≤ (n:ℝ) := by linarith [panel.size]
  refine (p₁.tax panel.law p _).trans ?_
  rw [smul_apply,smul_eq_mul]
  refine (mul_le_mul' le_rfl h).trans ?_
  have e := pow_le_pow_right' (cheap r B A) (twig_size a.twigs small)
  refine (mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.mpr (menu_card small))
    (mul_le_mul' le_rfl (mul_le_mul' e le_rfl)))).trans ?_
  rw [regionFee,sub_eq_add_neg,power_plus panel.positive]
  unfold FirstEquality.power
  exact le_of_eq (by ring)
end Seat

end
end CoulombR3.Section3.Specification
