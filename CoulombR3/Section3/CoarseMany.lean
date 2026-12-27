import CoulombR3.Section3.CoarsePresent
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

abbrev ManyList (tree : q.tree.IsTree) (r M₀ : ℕ) :=
  {i : Finset (Ed q) × ↥(Coordinates.edges H.coe).powerset // Packed tree r M₀ i.2.val}

def HasMany (B : ExtendedBackground) (A d : ℝ) (r M₀ : ℕ) (q : Branch H)
    (P : GroupSystem n) (v : Times q) :=
  FanPathBound (presentGraph P B.T A) M₀ ∧
    ∃ (tree : q.tree.IsTree) (J : Finset (Sym2 H.verts)), J ⊆ Coordinates.edges H.coe ∧
      packK (2*r) M₀ ≤ J.card ∧
      (∀ e ∈ J, IsPresentChord q.tree tree (present H B A P) e) ∧
      ∀ a b, s(a,b) ∈ J → chordCycleLen q.tree s(a,b) ≤ 300 →
        ∀ j, OnPath tree a b j → PointCheck B A d P v j

lemma many_active (a : HasMany B A d r₀ M₀ q P v) : 0 < H.edgeSet.ncard := by
  obtain ⟨_,_,J,t,k,_⟩ := a
  rw [←edge_count]
  exact lt_of_lt_of_le (by unfold packK; omega : 0 < packK (2*r₀) M₀) (k.trans (Finset.card_le_card t))

include panel in
theorem Panel.usemany (away : Away o x) (mE : MeasurableSet E₁) (r : 0 < r₀)
    (l : Restriction w B U M ε d Z D A k b m o x F₀ use anchor E₁ (HasMany B A d r₀ M₀ q)) :
    raw39 w B U A q m F₀ use E₁ ≤
      charge39 w n H.edgeSet.ncard r₀ (taxCount F₀ q use id) (unit39 w B A C) := by
  rcases E₁.eq_empty_or_nonempty with rfl|⟨⟨a,z⟩,h⟩
  · simp [raw39]
  obtain ⟨e,g⟩ := l a z h
  have sub := e.earlier.span.2.1
  let tree := e.earlier.span.2.2
  let I := ManyList tree r₀ M₀
  let menu := fun i : I => crowd tree x i.val.1 i.val.2.val
  have count : Fintype.card I ≤ 8^H.edgeSet.ncard :=
    (Fintype.card_subtype_le _).trans (choices q tree sub).2
  refine panel.full (anchor:=anchor) menu tree away count (many_active g)
    sub mE ?_ (fun _ _ _ f => f) ?_
  · intro a z t
    obtain ⟨e,f,_,J,s,k,q₁,p⟩ := l a z t
    obtain ⟨σ,u⟩ := e.mark
    have cost : Packed tree r₀ M₀ J :=
      ⟨r,k,_,actual_fan H f,q₁⟩
    let i : I := ⟨(σ,⟨J,Finset.mem_powerset.mpr s⟩),cost⟩
    refine ⟨e,i,u,?_⟩
    intro a b h
    have m := q₁ _ h
    exact ⟨(present_edge m).1,(present_edge m).2,fun l =>
      cycle_live o _ m (p a b h l)⟩
  intro i s
  exact panel.paid.many tree x i.val.1 i.val.2.val i.property s

end
end CoulombR3.Section3.TreeVolume
