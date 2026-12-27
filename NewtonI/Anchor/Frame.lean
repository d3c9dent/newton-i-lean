import NewtonI.Anchor.Pair

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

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
end NewtonI.Anchor
