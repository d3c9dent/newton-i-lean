import NewtonI.Seed.Book
import CoulombR3.Section3.SeedRoute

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

variable {e : Sym2 H.verts}
lemma ChosenPlan.keep_mark (a : ChosenPlan P bg V x cut p q) (pr : CutOK P V cut) (b : PrefixOK P ch C₀)
    (h : embedEdge H e ∈ P.marked (nu bg)) : e ∉ p.L := by
  intro out
  have k := marked_fused b h
  have r := P.G.fuse_weight P.L (P.sizes b.stop) k
  have d : P.L.nu = nu bg := by rw [Trial.L,b.choice]; rfl
  have t : P.N^zeta bg < (pinRates P bg p).mass e :=
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (show zeta bg < (1:ℝ)/3-5*P.L.nu by rw [d]; exact zeta_nu bg)) r
  have g := a.written.full.book rfl (a.sound h₀).blank.rooted
  have small (j : ℕ) (hj : j < q.order.π.count) :
      (pinRates P bg p).lo j ≤ P.N^zeta bg ∧ (pinRates P bg p).hi j ≤ P.N^zeta bg := by
    have k := PinLedger.slot_count ((hj.trans_le a.short).trans a.valid.2.2.2.2.2.1)
    obtain ⟨lo,_,_,_,hi,_⟩ := (pinLimits bg).tests p.i a.valid.1 j k
    change P.N ^ (-pinA bg p.i j) ≤ P.N^zeta bg ∧ P.N ^ pinB bg p.i j ≤ P.N^zeta bg
    unfold zeta
    exact ⟨Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg]),
      Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg])⟩
  have m : e ∈ covered q.order.moves := by
    have u : e ∈ q.order.π.omitted := a.eq.symm ▸ List.mem_toFinset.mpr out
    rw [Order.moves,covered_append]
    rcases Finset.mem_union.mp u with he|he
    · exact Finset.mem_union_left _ he
    rcases Finset.mem_union.mp he with he|he
    · rw [a.mid] at he
      obtain ⟨d,sd,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toFinset.mp he)
      have k := (pr d sd).2
      have v : P.L.lam = lam bg := by rw [Trial.L,b.choice];rfl
      exact False.elim (t.not_ge (k.trans (Real.rpow_le_rpow_of_exponent_le P.one
        (by rw [v]; unfold zeta; linarith only [lam_pos bg]))))
    exact Finset.mem_union_right _ he
  obtain ⟨_,_,u,_⟩ := group_of_high g m t small
  obtain ⟨f,hf,adj⟩ := u.beside
  have lo := r.trans ((u.least _ hf).trans (P.G.fuse_neighbor P.L (P.sizes b.stop) b.stop.tests k adj))
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
    (show 1/3-P.L.rho/2 < 1/3-5*P.L.nu by linarith [P.L.five_nu_lt_half_rho])).not_ge lo

lemma ChosenPlan.kept (a : ChosenPlan P bg V x cut p q) (pr : CutOK P V cut) (b : PrefixOK P ch C₀) (f : Frame p q)
    (e : PairId A.n) (m : e ∈ H.edgeSet) (h : e ∈ P.marked (nu bg)) :
    e ∈ FirstEquality.retained H q.tree := by
  rw [← H.image_coe_edgeSet_coe] at m
  obtain ⟨u,t,rfl⟩ := m
  have y : u ∈ q.order.forest.edgeSet := by
    rw [f.forest,PinLedger.Plan.U,edgeSet_deleteEdges]
    exact ⟨t,a.keep_mark pr b h⟩
  exact Finset.mem_image.mpr ⟨u,SimpleGraph.mem_edgeFinset.mpr (edgeSet_mono f.below y),rfl⟩

lemma ChosenPlan.rank_identity (a : ChosenPlan P bg V x cut p q) (pr : CutOK P V cut) (b : PrefixOK P ch C₀) (f : Frame p q) :
    Pins.rankH (P.marked (nu bg)) H = FirstEquality.rank q (marks P bg H) := by
  rw [tax_split f.within (f.isTree a.valid) _ (a.kept pr b f), FirstEquality.rank,taxCount]
  congr 2
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,discounted,id_eq,tagged,
    Set.notMem_empty,not_false_eq_true,and_true]
  refine ⟨fun h => ⟨?_,mem_label f.within i,h⟩,fun h => h.2.2⟩
  apply not_not.mpr
  rw [f.forest,PinLedger.Plan.U,edgeSet_deleteEdges]
  exact ⟨edgeSet_mono f.within i.property, a.keep_mark pr b h⟩

lemma ChosenPlan.paid (a : ChosenPlan P bg V x cut p q) (pr : CutOK P V cut)
    (b : PrefixOK P ch C₀) : Specification.Kept q (marks P bg H) := by
  intro e m
  obtain ⟨j,rfl⟩ := (mem_retained q).mp (a.kept pr b a.frame _ m.1 m.2)
  refine ⟨j,rfl,fun w => ?_⟩
  apply w
  rw [a.frame.forest,PinLedger.Plan.U,edgeSet_deleteEdges]
  exact ⟨edgeSet_mono a.frame.within j.property,a.keep_mark pr b m.2⟩

lemma ChosenPlan.held (a : ChosenPlan P bg V x cut p q) (con : V.Connected) :
    TreeVolume.Held (a.frame.isTree a.valid) V := by
  obtain ⟨X,Y,_,_,_,eq,_⟩ := a.inside
  refine ⟨?_,a.long⟩
  intro l hl v hv
  let f : V.coe →g V.spanningCoe := ⟨Subtype.val,fun h => h⟩
  have b : V.spanningCoe.Reachable l v := (con.coe.preconnected ⟨l,hl⟩ ⟨v,hv⟩).map f
  have lt : restoreBridges V.spanningCoe (Y.map (embedEdge V)) ≤ q.tree := eq.symm.le.trans inf_le_left
  have ac : (V.spanningCoe.deleteEdges {e | e ∈ Y.map (embedEdge V)}).IsAcyclic := by
    intro u p h
    have z := (survive _ _).trans lt
    exact (a.frame.isTree a.valid).isAcyclic (p.mapLe z) (h.mapLe z)
  rw [eq]
  exact ((restoreBridges_isAcyclic_and_reachable _ _ ac).2 l v).mpr b

end
end NewtonI.Seed
