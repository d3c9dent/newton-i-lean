import CoulombR3.Section3.VolumeReal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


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
variable {v : Times q}
namespace Rows
variable (r : Rows q x)

def row (e : Ed q) := r.index.symm (some e)
lemma lookup (e : Ed q) : r.index (r.row e) = some e := r.index.apply_symm_apply _
lemma row_ne (e : Ed q) : r.row e ≠ x := by
  intro h; have a := r.lookup e; rw [h,r.zero] at a; contradiction

lemma row_of (e : Ed q) (h : q.order.blank.parent y = some z) (a : e.val = s(y,z)) :
    r.row e = y := by
  obtain ⟨u,b,c⟩ := r.link _ _ h
  have k : e = u := Subtype.ext (a.trans c.symm)
  exact r.index.injective ((r.lookup e).trans (by rw [b,k]))

lemma at_extra (u : Extra q x) :
    ∃ e, r.row e = u.val := by
  cases a : r.index u.val with
  | none => exact (u.property (.inl (r.index.injective (a.trans r.zero.symm)))).elim
  | some e => exact ⟨e,r.index.injective ((r.lookup e).trans a.symm)⟩

def bridge (u : Extra q x) : Ed q := (r.at_extra u).choose
lemma at_bridge (u : Extra q x) : r.row (r.bridge u) = u.val := (r.at_extra u).choose_spec

lemma forest (s : q.order.Sound w) {e : Ed q} (h : e.val ∈ q.order.forest.edgeSet) :
    ∃ u, q.order.blank.parent (r.row e) = some u ∧ e.val = s(r.row e,u) := by
  obtain ⟨v,hv⟩ := e
  induction v using Sym2.inductionOn with
  | _ y z =>
    rcases s.blank.join (show q.order.forest.Adj y z from h) with a|a
    · exact ⟨z,by rw [r.row_of ⟨_,hv⟩ a rfl]; exact a,by rw [r.row_of ⟨_,hv⟩ a rfl]⟩
    have b : (⟨s(y,z),hv⟩ : Ed q).val = s(z,y) := Sym2.eq_swap
    exact ⟨y,by rw [r.row_of ⟨_,hv⟩ a b]; exact a,by rw [r.row_of ⟨_,hv⟩ a b]; exact b⟩

lemma bridge_off (s : q.order.Sound w) (u : Extra q x) :
    (r.bridge u).val ∉ q.order.forest.edgeSet := by
  intro m
  obtain ⟨v,a,_⟩ := r.forest s m
  rw [r.at_bridge] at a
  exact u.property (.inr (by simp [a]))

include r in
lemma number (s : q.order.Sound w) (sub : q.tree ≤ H.coe) :
    Fintype.card (Extra q x) ≤ 2*w.g := by
  have h : q.order.π.omitted.card ≤ 2*w.g := by exact_mod_cast s.drop.size
  refine le_trans ?_ h
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun i => (r.bridge i).val)
  · intro u _
    by_contra a
    apply r.bridge_off s u
    rw [Order.forest,Plan.tree,edgeSet_deleteEdges]
    exact ⟨edgeSet_mono sub (r.bridge u).property,a⟩
  intro u _ v _ eq
  exact Subtype.ext ((r.at_bridge u).symm.trans
    ((congrArg r.row (Subtype.ext eq)).trans (r.at_bridge v)))

end Rows

end
end CoulombR3.Section3.TreeVolume
