import NewtonI.Seed.Keep
import CoulombR3.Section3.SeedCode

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {I J D₀ : Full A.n} {L : LocalTestParams} {u₀ : ℝ → Prop}
  {X₀ : Chart A} {j : ℕ} {b η δ : ℝ}
variable {r : ℕ} {M : SimpleGraph H.verts} {L₀ : List (Sym2 H.verts)}
    {V : H.coe.Subgraph} {x : V.verts} {cut : Option (Sym2 V.verts)}
    {ρ : H.verts → H.verts}
open NewtonI.Forest

variable {X₁ K : List (Sym2 H.verts)} {Y : List (Sym2 V.verts)}
    {zi : V.verts → V.verts} {T : Finset (Sym2 H.verts)}
    {π : CoulombR3.Section3.Coordinates.Plan H.verts}
open CoulombR3.Section3.Coordinates.Tree

abbrev Pass (bg : Physical.Background) {err : ℝ} (h : 0 < err) {n : ℕ} (H : Full n) :=
  Specification.Route (scaleRange bg h) H

def decode (t : Pass bg h₀ H) : PinLedger.Plan H :=
  ⟨t.i,t.q.order.R,t.q.deleted,t.q.order.z,t.S.toFinset⟩

lemma frame (t : Pass bg h₀ H) : Frame (decode t) t.q := ⟨forest_eq _ t.eq,rfl,rfl,rfl⟩

def Agrees (P : Trial A) (t : Pass bg h₀ H) :=
  ChosenPlan P bg t.J t.ξ t.cut (decode t) t.q ∧ CutOK P t.J t.cut ∧ t.F = marks P bg H

lemma Agrees.rank_eq {t : Pass bg h₀ H} (u : Agrees P t) :
    Pins.rankH (P.marked (nu bg)) H =
    rank P bg (t.J.map H.hom) + Specification.delta t.q t.J t.F := by
  exact Specification.excess_eq t.tree t.held t.conn t.span t.dist
    (fun e m => by rw [u.2.2];exact ⟨fun i => ⟨m,i⟩,And.right⟩)

lemma ChosenPlan.route (a : ChosenPlan P bg V x cut p q) (pr : CutOK P V cut)
    (b : Chosen P ch C₀ H) (con : V.Connected) :
    ∃ t : Pass bg h₀ H, Agrees P t ∧ decode t = p ∧ t.q = q ∧ t.J = V ∧ t.ξ.val = x.val := by
  let F := marks P bg H
  have f : ∀ j ∈ H.edgeSet, j ∈ P.marked (nu bg) ↔ j ∈ F :=
    fun _ h => ⟨fun u => ⟨h,u⟩,And.right⟩
  have small : Pins.rankH (P.marked (nu bg)) H < (scaleRange bg h₀).g := by
    obtain ⟨X,u,_,hr,_⟩ := b.selected.2
    rw [ranks_g] at hr
    rw [← u]
    exact hr
  have held := a.held con
  have u : Specification.delta q V F < (scaleRange bg h₀).g := by
    rw [Specification.excess_eq (a.frame.isTree a.valid) held con a.frame.within
      (show F ⊆ H.edgeSet from inter_subset_left) f] at small
    exact lt_of_le_of_lt (Nat.le_add_left ..) small
  have m := a.valid.2.2.2.2.2.2.2.2.2.2.2.1
  let t : Pass bg h₀ H := ⟨q,p.i,F,↑p.paths,V,x,cut,a.sound h₀,
    a.list.symm ▸ a.valid.2.2.2.2.1,by rw [a.list];exact a.eq,a.mid,a.frame.below,
    a.frame.within,a.frame.isTree a.valid,a.stay _ _ (.refl _) x.2,a.valid.1,
    inter_subset_left,m.trans (edgeSet_mono (deleteEdges_le ..)),
    (a.rank_identity pr b.toPrefixOK a.frame).symm.trans_lt small,u,con,held,
    a.locked,a.sizes,a.paid pr b.toPrefixOK,a.center⟩
  have same : decode t = p := by
    have e : t.S = ↑p.paths := rfl
    unfold decode
    rw [e,Finset.toFinset_coe]
    change PinLedger.Plan.mk p.i q.order.R q.deleted q.order.z p.paths = _
    rw [a.list,a.frame.pair,a.frame.root]
  exact ⟨t,⟨by rw [same];exact a,pr,rfl⟩,same,rfl,rfl,rfl⟩

lemma Grown.local_connected (h : Grown P bg I J) (m : J ≤ H) :
    (localize J H).Connected := by
  have t : Ended P.N (seedEta bg) (alpha bg) (seedB bg) P.eventW (Gcut bg) (seedK bg) I
      ((localize J H).map H.hom) := by rw [Specification.within m];exact h.ended
  exact (transfer_seed _ (alpha_pos bg) t).2.2.2.1

lemma Grown.pass (h : Grown P bg I J) (s : Stop.Usable P ch C₀ C) (a : Tuned bg ch Mp C₀ A.n)
    (m : H ∈ retained P ch J) {y : J.verts} {cut : Option (Sym2 (localize J H).verts)}
    (c : ChosenPlan P bg (localize J H) (rootAt y (retained_le m).1) cut p q)
    (pr : CutOK P (localize J H) cut) :
    ∃ t : Pass bg h₀ H, Agrees P t ∧ decode t = p ∧ t.q = q ∧ t.J.map H.hom = J ∧
      t.ξ.val.val = y.val := by
  obtain ⟨t,e,k,f,g,w⟩ := c.route pr (s.toPrefixOK.chosen a m) (h.local_connected (retained_le m).1)
  exact ⟨t,e,k,f,by rw [g];exact Specification.within (retained_le m).1,congrArg Subtype.val w⟩

end
end NewtonI.Seed

