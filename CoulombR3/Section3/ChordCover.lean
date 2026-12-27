import CoulombR3.Section3.ChordTriangle
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

variable {H₁ Q D₁ D₂ : ℝ} {Z₁ Y₁ X₁ : ℝ → PhasePoint}

variable (f : Rates B W C H₁ n) (fld : Kick.Field B L)
  (g : Simulation h B W C H₁ Q T n (h.bundle o) (curve h r B U L n mode o))
  (c : Clear h (gap n) (floorV n) o)
  (hit : Hit n (curve h r B U L n mode o x t) (curve h r B U L n mode o y t))
  (ht : t ∈ Icc 0 T)

include f fld g c hit ht in
lemma cover (info : Triangle h x y → Sound h T n (h.bundle o) x) (z : Outcome h (h.bundle o) (gap n) t x y) :
    o ∈ zone h r B U L n mode W := by
  have ts : t ∈ Icc 0 B.T := Icc_subset_Icc le_rfl g.fits ht
  right
  rcases z with ⟨a,m⟩|⟨a,b,l,j,k⟩|⟨a,u⟩
  · refine mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨y,Or.inl ?_⟩⟩⟩
    exact ⟨⟨a,a.1,.inl rfl⟩,g.open_pin h a.1 _,g.bounded _,g.bounded _,
      t,ts,hit.1,m,seek ts (g.time h a.1)⟩
  · refine mem_iUnion.mpr ⟨h.pred x,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨y,Or.inl ?_⟩⟩⟩
    refine ⟨⟨b,a,.inr rfl⟩,⟨g.time h b.1,g.time h a,.inr j⟩,
      g.bounded _,g.bounded _,t,ts,hit.1,k,?_⟩
    have e : x ≠ h.pred x := by
      intro p
      have i := h.below x a.1
      rw [←p] at i;omega
    rw [allowance,ite_eq_right e];exact l.le
  obtain ⟨d,p⟩ := triangle h f fld g c hit ht a (info a) u
  refine mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨y,Or.inr ?_⟩⟩⟩
  exact ⟨⟨⟨a.1,ends h _ a.2.1⟩,a.1,.inl rfl⟩,g.open_pin h a.1 _,g.bounded _,g.bounded _,
    t,ts,p,d,seek ts (g.time h a.1)⟩

lemma take_side (ne : x ≠ y) (away : ¬D.Adj x y)
    (m : h.free x) (low₀ : D.dist h.left y ≤ D.dist h.left x ∨ ¬h.free y)
    (tight₀ : Tight B L n) (t : ℝ) (ap : Apart h (gap n) p) :
    Outcome h p (gap n) t x y ∨ Outcome h p (gap n) t y x := by
  refine choose h tight₀.fine.1 ap m low₀ ne ?_ t
  intro q
  have e := h.layout.edge_mem (h.idx x)
  rw [←h.out_line,h.out_idx m.1,q] at e
  exact away e

lemma orient (ne : x ≠ y) (away : ¬D.Adj x y)
    (tight₀ : Tight B L n) (t : ℝ) (ap : Apart h (gap n) p) :
    Outcome h p (gap n) t x y ∨ Outcome h p (gap n) t y x := by
  by_cases a : h.free x
  · by_cases b : h.free y
    · rcases le_total (D.dist h.left y) (D.dist h.left x) with u|u
      · exact take_side h ne away a (.inl u) tight₀ t ap
      exact (take_side h ne.symm (fun b => away b.symm) b (.inl u) tight₀ t ap).symm
    exact take_side h ne away a (.inr b) tight₀ t ap
  by_cases b : h.free y
  · exact (take_side h ne.symm (fun b => away b.symm) b (.inr a) tight₀ t ap).symm
  have e : D.Adj h.left h.right := by
    have u := h.layout.edge_mem h.slot
    rw [h.names] at u
    exact u
  unfold Frame.free at a b
  push Not at a b
  by_cases u : x = h.left
  · exact False.elim (away (by rw [u,b (fun i => ne (u.trans i.symm))];exact e))
  have j := a u
  have i : y = h.left := by by_contra p;exact ne (j.trans (b p).symm)
  exact False.elim (away (by rw [j,i]; exact e.symm))

include f fld hit ht in
theorem capture (ne : x ≠ y) (away : ¬D.Adj x y) (tight₀ : Tight B L n)
    (actual : Clear h (gap n) (floorV n) o →
      Simulation h B W C H₁ Q T n (h.bundle o) (curve h r B U L n mode o) ∧
      (Triangle h x y → Sound h T n (h.bundle o) x) ∧
      (Triangle h y x → Sound h T n (h.bundle o) y)) :
    o ∈ zone h r B U L n mode W := by
  by_cases b : o ∈ remove h (gap n) (floorV n)
  · exact Or.inl b
  have u := clear h b
  obtain ⟨z,v,w⟩ := actual u
  rcases orient h ne away tight₀ t u.1 with i|i
  · exact cover h f fld z u hit ht v i
  exact cover h f fld z u hit.symm ht w i
end Pivot

end
end CoulombR3.Section3.OneChord
