import CoulombR3.Section3.CoarseSection
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}

variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}

variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction

variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}

variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

variable (panel : Panel w B U M ε d Z D A C k b n data)
  {anchor : (Ed q → RoughPin) → ℝ} {a : Ed q → RoughPin} {z₂ : Phases (Ed q) × PhasePoint}
  {E₁ : Set (Config (Ed q))}

variable {J : H.coe.Subgraph} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

variable {s₁ : ℝ} {fixed : {v // ¬outside J v} → RoughPin} {pins : Subtype (outside J) → RoughPin}
    {z₄ : PhasePoint}

variable {G₁ : Set (Subtype (outside J) → RoughPin)}

include panel in
theorem Panel.conditional (r : x ∈ J.verts) (away : Away o x)
    (cond : Conditional w B U M ε d Z D A k b ξ cut tree o x F₀ use z₄ s₁ a G₁) :
    exteriorFee w B U A (.specified J ξ cut) tree F₀ use r G₁ ≤
      charge39 w n H.edgeSet.ncard 1 (taxCount F₀ q use (freeEdge tree x r))
        (unit39 w B A C) := by
  rcases G₁.eq_empty_or_nonempty with z|⟨p,y⟩
  · rw [z,measure_empty]; exact bot_le
  obtain ⟨e,_,_,_,ex,_⟩ := cond p y
  have sub := e.earlier.span.2.1
  have act := active_edge ex.1
  let I := OuterList tree J x
  have card : Fintype.card I ≤ 8^H.edgeSet.ncard :=
    (Fintype.card_subtype_le _).trans (single_count tree sub)
  let m := Mode.specified J ξ cut
  let ν := net w B U A q m F₀ use
  let μ := assign tree x ν
  have law : BranchLaw w B A x μ := assign_ok tree x panel.law m F₀ use
  let P := Measure.pi fun y : Subtype (outside J) => μ y
  let R (l : I) := fixedBoard w B data.field C l z₄ s₁ a
  have f : P G₁ ≤ (Fintype.card I:ℝ≥0∞) * cost39 w B A q 1 := by
    have b : ∀ l : I, P (R l) ≤ cost39 w B A q 1 :=
      fun l => panel.fixed_bill r e.held l law z₄ s₁ a
    exact le_trans (measure_mono (panel.freeze r away cond)) <|
      (measure_iUnion_fintype_le P R).trans
        ((Finset.sum_le_sum fun i _ => b i).trans (by simp))
  unfold exteriorFee
  rw [pay_subset panel.positive w B U A panel.law,smul_apply,smul_eq_mul,
    ←free_law tree r]
  apply le_trans _ (cost_final w B A C q _ 1 (Fintype.card I) panel.positive act
    (tr_count sub).1 card)
  have u : cost39 w B A q 1 ≤ max 1 (volume39 w B C)*cost39 w B A q 1 :=
    le_mul_of_one_le_left bot_le (le_max_left ..)
  exact mul_le_mul' le_rfl (f.trans (mul_le_mul' le_rfl u))

lemma charge_mono (w : Coordinates.Range) (k r i j : ℕ) (K : ℝ≥0∞)
    (hn : 1 ≤ (n:ℝ)) (h : i ≤ j) : charge39 w n k r i K ≤ charge39 w n k r j K := by
  unfold charge39
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hn ?_))
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast h : (i:ℝ) ≤ j)
    (by positivity [w.p.hnu_pos])) le_rfl

include panel in
lemma Panel.general {ask : GroupSystem n → Times q → Prop}
    (l : Restriction w B U M ε d Z D A k b m o x F₀ use anchor E₁ ask)
    (h : raw39 w B U A q m F₀ use E₁ ≤
      charge39 w n H.edgeSet.ncard r₀ (taxCount F₀ q use id) (unit39 w B A C)) :
    raw39 w B U A q m F₀ use E₁ ≤ charge39 w n H.edgeSet.ncard r₀ w.g (unit39 w B A C) := by
  rcases E₁.eq_empty_or_nonempty with rfl|⟨⟨a,z⟩,f⟩
  · simp [raw39]
  obtain ⟨e,_⟩ := l a z f
  exact h.trans (charge_mono w _ _ _ _ _ (by linarith [panel.size])
    (e.earlier.count use id injective_id))

end
end CoulombR3.Section3.TreeVolume
