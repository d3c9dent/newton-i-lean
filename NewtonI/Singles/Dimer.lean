import NewtonI.Run.Paper

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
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
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

lemma edge_weight (P : Trial A) (e : Edge A.n) : P.eventW (key e) = P.G.w e := by
  simp only [eventW,Trial.label,edge_key]

lemma pair_path (e : Edge A.n) : ∃ z : (dimer e).verts,
    ∀ v, (dimer e).coe.dist z v ≤ 2 := by
  let z : (dimer e).verts := ⟨e.l,by simp [dimer,subgraphOfAdj_verts]⟩
  refine ⟨z,fun v => ?_⟩
  have h := v.property
  simp only [dimer,subgraphOfAdj_verts,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with t|t
  · have eq : v = z := Subtype.ext t
    rw [eq,dist_self]
    decide
  · have a : (dimer e).coe.Adj z v := by
      change (dimer e).Adj e.l v.val
      rw [t]
      exact Subgraph.mem_edgeSet.mp (dimer_mem.mp (le_refl (dimer e)))
    exact (SimpleGraph.dist_le (Walk.cons a Walk.nil)).trans (by simp)

lemma pair_factor (P : Trial A) (e : Edge A.n) (r : Ranks) :
    capFactor (P.N^r.ζ) P.eventW (dimer e) *
      ∏ l ∈ (Set.toFinite (dimer e).edgeSet).toFinset, P.eventW l = P.G.w e := by
  have es : (Set.toFinite (dimer e).edgeSet).toFinset = {key e} := by
    ext x; simp [dimer,Timing.key]
  have cap : capFactor (P.N^r.ζ) P.eventW (dimer e) = 1 := P.star_cap (P:=r) e.ne
  rw [cap,one_mul,es,Finset.prod_singleton,edge_weight]

lemma pair_rank (P : Trial A) (e : Edge A.n) (r : Ranks) :
    P.markRank r (dimer e) = if key e ∈ P.marked r.ν then 1 else 0 := by
  have ha : (dimer e).verts.ncard = 2 := by
    rw [dimer,subgraphOfAdj_verts,Set.ncard_pair e.ne]
  have he : (dimer e).edgeSet = {key e} := starEdge_edge e.ne
  unfold markRank seedRank29 mark29
  rw [Nat.card_coe_set_eq,ha,he,ncard_singleton]
  by_cases h : key e ∈ P.marked r.ν
  · rw [ite_eq_left h,Set.singleton_inter_of_mem h,ncard_singleton]
  · rw [ite_eq_right h,Set.singleton_inter_of_notMem h,ncard_empty]

def tilt (P : Trial A) (bg : Physical.Background) (h₀ : 0 < err) (e : Edge A.n) :=
  tilt29 P.N (alpha bg) (P.markRank (ranks bg err h₀) (dimer e))

abbrev tiltFloor (P : Trial A) (bg : Physical.Background) := fun _ : ℕ => P.N^(-4*alpha bg)

lemma pair_case (ch : FixedChoice bg err h₀) (h : P.N^(-2:ℝ) ≤ P.G.w e) :
    P.Cases (ranks bg err h₀) ch.c ch.B (alpha bg) (k1 bg err)
      (dimer e) (tilt P bg h₀ e) (tiltFloor P bg) := by
  refine .inr ⟨starEdge_connected e.ne,?_,?_,?_,rfl,rfl⟩
  · change (starEdge (A:=A) e.ne).edgeSet.ncard ≤ _
    rw [starEdge_ncard]; exact le_trans (by decide : 1 ≤ 2) (k1_ge_two bg err)
  · rw [pair_rank]; have := (ranks bg err h₀).range.2.1; split <;> omega
  · rw [pair_factor]; exact h

end
end NewtonI.Singles

