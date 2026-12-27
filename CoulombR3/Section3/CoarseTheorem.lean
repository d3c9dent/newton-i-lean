import CoulombR3.Section3.CoarseConditional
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

def Charges (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A : ℝ) (k b n : ℕ) (K : ℝ≥0∞) :=
  ∀ {H : Full n} {q : Branch H} {m : Mode H} {o : Orientation q} {x : H.verts}
      {F₀ : Set (Sym2 (Fin n))} {use : Set (Ed q)}, Away o x →
    (∀ (anchor : (Ed q → RoughPin) → ℝ) (E : Set (Config (Ed q))), MeasurableSet E →
      Restriction w B U M ε d Z D A k b m o x F₀ use anchor E (HasOne B A d · o) →
      raw39 w B U A q m F₀ use E ≤ charge39 w n H.edgeSet.ncard 1 (taxCount F₀ q use id) K ∧
      raw39 w B U A q m F₀ use E ≤ charge39 w n H.edgeSet.ncard 1 w.g K) ∧
    (∀ (J : H.coe.Subgraph) (ξ : J.verts) (cut : Option (Sym2 J.verts))
      (tree : q.tree.IsTree) (r : x ∈ J.verts) (z : PhasePoint) (s : ℝ) (a : Ed q → RoughPin)
      (Q : Set (Subtype (outside J) → RoughPin)),
      Conditional w B U M ε d Z D A k b ξ cut tree o x F₀ use z s a Q →
      exteriorFee w B U A (.specified J ξ cut) tree F₀ use r Q ≤
        charge39 w n H.edgeSet.ncard 1 (taxCount F₀ q use (freeEdge tree x r)) K ∧
      exteriorFee w B U A (.specified J ξ cut) tree F₀ use r Q ≤
        charge39 w n H.edgeSet.ncard 1 w.g K) ∧
    (∀ (anchor : (Ed q → RoughPin) → ℝ) (E : Set (Config (Ed q))) (r M₀ : ℕ),
      MeasurableSet E → 0 < r →
      Restriction w B U M ε d Z D A k b m o x F₀ use anchor E (HasMany B A d r M₀ q) →
      raw39 w B U A q m F₀ use E ≤ charge39 w n H.edgeSet.ncard r (taxCount F₀ q use id) K ∧
      raw39 w B U A q m F₀ use E ≤ charge39 w n H.edgeSet.ncard r w.g K)

include panel in
theorem Panel.charges : Charges w B U M ε d Z D A k b n (unit39 w B A C) := by
  intro H q m o x F₀ use away
  refine ⟨?_,?_,?_⟩
  · intro t E h u
    have a := panel.useone away h u
    exact ⟨a,panel.general u a⟩
  · intro J ξ cut tree r z s a Q h
    have b := panel.conditional r away h
    refine ⟨b,?_⟩
    rcases Q.eq_empty_or_nonempty with rfl|⟨p,y⟩
    · rw [measure_empty]; exact bot_le
    obtain ⟨e,_⟩ := h p y
    exact b.trans (charge_mono w _ _ _ _ _ (by linarith [panel.size])
      (e.earlier.count use _ (free_inj tree away r)))
  intro t E r M₀ h a u
  have v := panel.usemany away h a u
  exact ⟨v,panel.general u v⟩

/-- §3.9, p:usecoarse. Both versions of eq:useone and eq:usemany have
the same finite constant. The exponent counts only the charged integrated
pins and may also use the rank bound G. -/
theorem proposition_3_10_usecoarse {a T : ℝ} (S : Background.Solution a T)
    (cl : w.Clocks S.extended U M) (e : w.Tiny ε)
    (s : Pins.Slots w.g w.ν d) (g : w.γ < Restoration.top w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
    ∀ᶠ n : ℕ in atTop, Charges w S.extended U M ε d Z D A k b n K := by
  filter_upwards [install39 (data:=S.toRoughFieldData) cl (curvature S) e s g
    (field_model S)] with Z h
  intro D dp du k b
  filter_upwards [h D dp du k b] with A u
  obtain ⟨C,v⟩ := u.exists
  exact ⟨_,bill_finite w S.extended A C,v.mono fun _ t => t.charges⟩

end
end CoulombR3.Section3.TreeVolume
