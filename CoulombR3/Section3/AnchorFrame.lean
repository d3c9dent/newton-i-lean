import CoulombR3.Section3.AnchorFollowing
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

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


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}

structure Frame (D : SimpleGraph V) (I : Type) where
  layout : Spread.Layout D I
  left : V
  right : V
  slot : I
  names : layout.edge slot = s(left,right)

namespace Frame
variable (h : Frame D I)

def out (i : I) := (h.layout.reindex h.left h.right i).val
def old (i : I) := (h.layout.index i).val
def pred := stem h.layout.tree h.left h.right
def before := stem h.layout.tree h.layout.root h.layout.root
def idx (y : V) : I := if m : y ≠ h.left then
  (h.layout.reindex h.left h.right).symm ⟨y,m⟩ else h.slot

lemma old_line (i : I) : s(h.old i,h.before (h.old i)) = h.layout.edge i := rfl
lemma out_line (i : I) : s(h.out i,h.pred (h.out i)) = h.layout.edge i :=
  h.layout.reindex_eq .. 

lemma out_ne (i : I) : h.out i ≠ h.left :=
  (h.layout.reindex h.left h.right i).property
lemma injective : Injective h.out :=
  fun _ _ e => (h.layout.reindex h.left h.right).injective (Subtype.ext e)
lemma edge_injective : Injective h.layout.edge :=
  fun _ _ e => (h.layout.index.trans
    (lane h.layout.tree h.layout.root h.layout.root)).injective (Subtype.ext e)
lemma out_slot : h.out h.slot = h.right ∧ h.pred h.right = h.left := by
  rcases Sym2.eq_iff.mp ((h.out_line _).trans h.names) with g|g
  · exact False.elim (h.out_ne _ g.1)
  exact ⟨g.1,by rw [←g.1];exact g.2⟩
lemma ne : h.left ≠ h.right := h.out_slot.1 ▸ (h.out_ne h.slot).symm

lemma out_idx (u : y₁ ≠ h.left) : h.out (h.idx y₁) = y₁ := by
  simp only [idx,dite_eq_left u,out,Equiv.apply_symm_apply]
lemma idx_out (i : I) : h.idx (h.out i) = i := h.injective (h.out_idx (h.out_ne i))

def free (y : V) := y ≠ h.left ∧ y ≠ h.right
lemma free_iff (i : I) : h.free (h.out i) ↔ i ≠ h.slot := by
  rw [free,←h.out_slot.1,ne_eq,ne_eq,h.injective.eq_iff]
  exact and_iff_right (h.out_ne _)
lemma below (y : V) (u : y ≠ h.left) : D.dist h.left (h.pred y)+1 = D.dist h.left y := by
  have d := far_pos h.layout.tree u
  rw [pred,first_stem d]
  exact (treeParent_spec ..).2

def direct (i : I) (z : PhasePoint) := if h.out i = h.old i then z else -z
lemma direct_sq (i : I) (z : PhasePoint) : h.direct i (h.direct i z) = z := by
  unfold direct;split <;> simp
lemma direct_norm (i : I) (z : PhasePoint) : ‖h.direct i z‖ = ‖z‖ :=
  by unfold direct;split <;> simp
lemma orient (i : I) (f : V → PhasePoint) :
    h.direct i (f (h.old i)-f (h.before (h.old i))) = f (h.out i)-f (h.pred (h.out i)) := by
  rcases Sym2.eq_iff.mp ((h.out_line i).trans (h.old_line i).symm) with e|e
  · rw [direct,ite_eq_left e.1,e.2,e.1]
  · by_cases g : h.out i = h.old i
    · rw [direct,ite_eq_left g]
      congr 1
      · rw [g]
      rw [e.2,←e.1,g]
    rw [direct,ite_eq_right g,e.2,e.1,neg_sub]
end Frame

end
end CoulombR3.Section3.Anchor
