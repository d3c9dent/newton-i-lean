import CoulombR3.Section3.CoarseCost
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

variable {z₄ : PhasePoint} {s : ℝ}
    (e : Evidence w B U M ε d Z D A k b m o x F₀ use a z₄ s)

def raw39 (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (q : Branch H) (m : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q))
    (E : Set (Config (Ed q))) :=
  ((Measure.pi (laws w B U A q m F₀ use)).prod volume) E

include panel in
lemma Panel.positive : 0 < (n:ℝ) := by linarith [panel.size]

include panel in
theorem Panel.full {I : Type} [Fintype I] (menu : I → Board q x)
    (tree : q.tree.IsTree) (away : Away o x) (cnt : Fintype.card I ≤ 8^H.edgeSet.ncard)
    (act : 0 < H.edgeSet.ncard) (sub : q.tree ≤ H.coe) (mE : MeasurableSet E₁)
    (cover : ∀ a z, (a,z) ∈ E₁ →
      ∃ (e : Evidence w B U M ε d Z D A k b m o x F₀ use a z (anchor a)) (i : I),
        (menu i).live B A d e.system o (observedTimes a))
    (short₁ : ∀ i a b, (menu i).short a b → chordCycleLen q.tree s(a,b) ≤ 300)
    (pay : ∀ i, (menu i).sound → ∀ μ : H.verts → Measure RoughPin, BranchLaw w B A x μ →
      ∀ z, Measure.pi μ ((menu i).event w B C data.field z) ≤ cost39 w B A q r₀) :
    raw39 w B U A q m F₀ use E₁ ≤
      charge39 w n H.edgeSet.ncard r₀ (taxCount F₀ q use id) (unit39 w B A C) := by
  let V := {i : I // (menu i).sound}
  let ν := net w B U A q m F₀ use
  let := net_fin panel.law q m F₀ use
  have l := assign_ok tree x panel.law m F₀ use
  have uv := blend (fun i : V => menu i.val) tree away data ν anchor E₁ mE
    (C:=C) (r₀:=r₀) (by
      intro a z ea
      obtain ⟨e,i,t⟩ := cover a z ea
      exact ⟨⟨i,e.ready panel _ t (short₁ i)⟩,e.lies panel away _ t
        (fun j => plant_at tree away a j) (plant_zero ..)⟩)
    l (fun i => pay i i.property _ l)
  have eq := pay_all panel.positive w B U A panel.law q m F₀ use
    (E₁.indicator fun _ => 1)
  simp only [integrate,lintegral_indicator mE,setLIntegral_one] at eq
  unfold raw39
  rw [eq]
  have card := (Fintype.card_le_of_injective (fun i : V => i.val) Subtype.val_injective).trans cnt
  refine le_trans ?_ (cost_final w B A C q (taxCount F₀ q use id) r₀ (Fintype.card V)
    panel.positive act (tr_count sub).1 card)
  exact mul_le_mul' le_rfl (uv.trans
    (mul_le_mul' le_rfl (mul_le_mul' (le_max_right ..) le_rfl)))

end
end CoulombR3.Section3.TreeVolume
