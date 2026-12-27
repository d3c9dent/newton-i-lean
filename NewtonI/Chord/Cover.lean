import NewtonI.Chord.Triangle

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

open CoulombR3.Section3.Anchor (pay)
variable {k₀ : ℝ}
open NewtonI.Seed (mu₁)

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

variable {H₁ Q D₁ D₂ : ℝ} {Z₁ Y₁ X₁ : ℝ → PhasePoint}

variable (f : Rates (L.bound+π₀.space.D.B.Emax) W C H₁ n)
  (g : Simulation h B W C H₁ Q T n (h.bundle o) (curve h B π₀ L mode o))
  (c : Clear h (gap n) (floorV n) o)
  (hit : Hit n (curve h B π₀ L mode o x t) (curve h B π₀ L mode o y t))
  (ht : t ∈ Icc 0 T)

include f g c hit ht in
lemma cover (info : Triangle h x y → Sound h T n (h.bundle o) x) (z : Outcome h (h.bundle o) (gap n) t x y) :
    o ∈ zone h B π₀ L mode W := by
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
  obtain ⟨d,p⟩ := triangle h f g c hit ht a (info a) u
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

include f hit ht in
theorem capture (ne : x ≠ y) (away : ¬D.Adj x y) (tight₀ : Tight B L n)
    (actual : Clear h (gap n) (floorV n) o →
      Simulation h B W C H₁ Q T n (h.bundle o) (curve h B π₀ L mode o) ∧
      (Triangle h x y → Sound h T n (h.bundle o) x) ∧
      (Triangle h y x → Sound h T n (h.bundle o) y)) :
    o ∈ zone h B π₀ L mode W := by
  by_cases b : o ∈ remove h (gap n) (floorV n)
  · exact Or.inl b
  have u := clear h b
  obtain ⟨z,v,w⟩ := actual u
  rcases orient h ne away tight₀ t u.1 with i|i
  · exact cover h f z u hit ht v i
  exact cover h f z u hit.symm ht w i
end Pivot

end
end NewtonI.Chord
