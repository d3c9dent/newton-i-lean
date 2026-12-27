import NewtonI.Plain.Marks
import NewtonI.Tree.Settle

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

section
variable {r : CoulombR3.Section3.Coordinates.Range} {Y : Full A.n} (t : Ticket r g Y)

def decode : PinLedger.Plan Y :=
  ⟨t.i,t.q.order.R,t.q.deleted,t.q.order.z,t.S.toFinset⟩
abbrev moves := t.q.order.π.outside
def tags : Set (Ed t.q) := {i | discounted t.F t.q ∅ i}

lemma frameOf : Frame (decode t) t.q := ⟨forest_eq _ t.eq,rfl,rfl,rfl⟩

lemma schemeOf {t : Ticket (scaleRange bg h₀) g Y} {d : ℝ} (e : Restore.Band bg d) :
    Scheme bg h₀ (decode t) t.q t.x d :=
  ⟨frameOf t,t.sound,t.tree,t.root,e,fun h => (h t.middle).elim⟩

lemma decoded (t : Ticket r g Y) (p : PinLedger.Plan Y)
    (l : List (Replay.Move Y.verts)) (eq : t.q = branch p l)
    (i : t.i = p.i) (s : t.S = ↑p.paths) : decode t = p ∧ moves t = l := by
  unfold decode moves
  rw [eq,i,s,Finset.toFinset_coe]
  exact ⟨rfl,rfl⟩
end

abbrev Entry (bg : Background) {err : ℝ} (h : 0 < err) (g : ℕ) {n : ℕ}
    (Y : Full n) := Ticket (scaleRange bg h) g Y

variable {t : Entry bg h₀ g H}

lemma entry_of (a : Script P bg p l) (b : Chosen P ch C₀ H)
    (he : Pins.rankH (P.marked (nu bg)) H = g) :
    ∃ t : Entry bg h₀ g H, decode t = p ∧ moves t = l ∧ t.F = marks P bg H := by
  have f := frame a
  obtain ⟨x⟩ := (f.isTree a.valid).connected.nonempty
  have ass := a.valid.2.2.2.2.2.2.2.2.2.1
  have m := a.valid.2.2.2.2.2.2.2.2.2.2.2.1
  have cut : g < (scaleRange bg h₀).g := by
    obtain ⟨J,hj,_,hr,_⟩ := b.selected.2
    rw [ranks_g] at hr
    rw [← he,← hj]
    exact hr
  let t : Entry bg h₀ g H := ⟨branch p l,p.i,p.z x,marks P bg H,↑p.paths,
    Tree.sound h₀ a,a.valid.2.2.2.2.1,omission a,rfl,rfl,f.below,f.within,f.isTree a.valid,
    (ass.2 x _ (ass.1 x)).symm,tree_free a.valid f,a.valid.1,inter_subset_left,
    m.trans (edgeSet_mono (deleteEdges_le ..)),(rank_identity a b.toPrefixOK f).symm.trans he,cut⟩
  obtain ⟨u,v⟩ := decoded t p l rfl rfl rfl
  exact ⟨t,u,v,rfl⟩

lemma pair_tagged (a : Script P bg (decode t) (moves t)) (b : PrefixOK P ch C₀)
    (m : t.F = marks P bg H) {i : Ed t.q} (h : i.val ∈ t.q.order.R.edgeSet) : i ∈ tags t := by
  have f := frameOf t
  rw [f.pair] at h
  have h₁ := a.valid.2.2.2.2.2.2.1
  have y : i.val ∈ t.q.order.forest.edgeSet := by rw [f.forest]; exact edgeSet_mono h₁ h
  have u : P.G.fuse P.L (P.label (embedEdge H i.val)) := by
    have mt := a.valid.2.2.1
    rw [mt] at h
    revert h
    generalize i.val = e
    induction e using Sym2.inductionOn with
    | _ x y => exact pinPairs_fuse P bg h₀ b.choice H (decode t).i x y
  refine ⟨not_not.mpr y,?_,notMem_empty _⟩
  unfold tagged
  rw [m]
  have hl := mem_label t.span i
  refine ⟨hl,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
  · exact (Trial.Complete _).not_isDiag_of_mem_edgeSet (H.edgeSet_subset hl)
  · have d : P.L.nu = nu bg := by rw [Trial.L,b.choice]; rfl
    rw [← d]
    exact u

lemma tag_valid (a : Script P bg (decode t) (moves t)) (b : PrefixOK P ch C₀)
    (m : t.F = marks P bg H) : ValidTag t.q P ∅ (tags t) := by
  refine ⟨fun _ h _ => pair_tagged a b m h,fun i h => marked_fused b ?_⟩
  have u := h.2.1
  rw [tagged,m] at u
  exact u.2

end
end NewtonI.Plain



