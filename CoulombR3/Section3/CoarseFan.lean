import CoulombR3.Section3.CoarseOne
import CoulombR3.Section2.FanPacking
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

lemma restrict_fan {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : SimpleGraph V} {G : SimpleGraph W} (f : D →g G) (inj : Injective f)
    (p : FanPathBound G M₀) : FanPathBound D M₀ := by
  intro x y k hk F h r
  have ff := List.map_injective_iff.mpr inj
  rw [←Finset.card_image_of_injective F ff]
  apply p (f x) (f y) k hk
  · intro u a
    obtain ⟨l,m,rfl⟩ := Finset.mem_image.mp a
    obtain ⟨⟨b,c,d,e,g,n₁,n₂,n₃⟩,k⟩ := h l m
    simp only [IsSimplePresentPath,List.length_map,List.head?_map,List.getLast?_map,d,e,
      Option.map_some,List.isChain_map,← List.map_dropLast,←List.map_tail]
    exact ⟨⟨b,c,trivial,trivial,g.imp (fun _ _ a => f.map_rel a),
      n₁.map inj,n₂.map inj,n₃.imp_left (List.Nodup.map inj)⟩,k⟩
  intro u hu v hv ne
  obtain ⟨l,a,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨l',b,rfl⟩ := Finset.mem_image.mp hv
  have dis := r a b (fun m => ne (congrArg (List.map f) m))
  simp only [InternallyDisjoint,pathInternals,←List.map_tail,←List.map_dropLast,
    Finset.disjoint_left,List.mem_toFinset,List.mem_map] at dis ⊢
  rintro _ ⟨x,h,rfl⟩ ⟨y,k,e⟩
  exact dis h ((inj e) ▸ k)

def present (H : Full n) (B : ExtendedBackground) (A : ℝ) (P : GroupSystem n) :=
  (presentGraph P B.T A).induce H.verts

lemma actual_fan (H : Full n) (f : FanPathBound (presentGraph P B.T A) M₀) :
    FanPathBound (present H B A P) M₀ :=
  restrict_fan (D:=present H B A P) ⟨Subtype.val,fun h => h⟩ Subtype.val_injective f

lemma present_edge (t : IsPresentChord q.tree tree (present H B A P) s(a₁,b₁)) :
    a₁ ≠ b₁ ∧ Seen B A P a₁ b₁ := by
  obtain ⟨a,b,r,e,_,g,_⟩ := t
  have pr : (presentGraph P B.T A).Adj a b := g
  rcases Sym2.eq_iff.mp r with m|m
  · rw [m.1,m.2]; exact ⟨e,pr.2⟩
  rw [m.1,m.2]
  exact ⟨e.symm,pr.symm.2⟩

end
end CoulombR3.Section3.TreeVolume
