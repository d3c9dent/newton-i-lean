import NewtonI.Plain.Forest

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

variable {e : Sym2 H.verts}

lemma marked_fused (b : PrefixOK P ch C₀) {e : PairId A.n} (h : e ∈ P.marked (nu bg)) :
    P.G.fuse P.L (P.label e) := by
  have d : P.L.nu = nu bg := by rw [Trial.L,b.choice]; rfl
  change P.G.Q (P.label e) ≤ P.N ^ (-(1 / 3 : ℝ) + P.L.nu)
  rw [d]
  exact (Finset.mem_filter.mp h).2.2

lemma keep_mark (a : Script P bg p l) (b : PrefixOK P ch C₀)
    (h : embedEdge H e ∈ P.marked (nu bg)) : e ∉ p.L := by
  intro out
  have k := marked_fused b h
  have r := P.G.fuse_weight P.L (P.sizes b.stop) k
  have d : P.L.nu = nu bg := by rw [Trial.L,b.choice]; rfl
  have t : P.N^zeta bg < (pinRates P bg p).mass e :=
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (show zeta bg < (1:ℝ)/3-5*P.L.nu by rw [d]; exact zeta_nu bg)) r
  have g := (a.ledger (u:=fun _ => 0) (t₀:=fun _ => 0)).1
  have small (j : ℕ) (hj : j < l.length) :
      (pinRates P bg p).lo j ≤ P.N^zeta bg ∧ (pinRates P bg p).hi j ≤ P.N^zeta bg := by
    have k := PinLedger.slot_count ((hj.trans_le a.short).trans a.valid.2.2.2.2.2.1)
    obtain ⟨lo,_,_,_,hi,_⟩ := (pinLimits bg).tests p.i a.valid.1 j k
    change P.N ^ (-pinA bg p.i j) ≤ P.N^zeta bg ∧ P.N ^ pinB bg p.i j ≤ P.N^zeta bg
    unfold zeta
    exact ⟨Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg]),
      Real.rpow_le_rpow_of_exponent_le P.one (by linarith [lam_pos bg])⟩
  have m : e ∈ covered l := by rw [a.covered,List.mem_toFinset]; exact out
  obtain ⟨_,_,u,_⟩ := group_of_high g m t small
  obtain ⟨f,hf,adj⟩ := u.beside
  have lo := r.trans ((u.least _ hf).trans (P.G.fuse_neighbor P.L (P.sizes b.stop) b.stop.tests k adj))
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
    (show 1/3-P.L.rho/2 < 1/3-5*P.L.nu by linarith [P.L.five_nu_lt_half_rho])).not_ge lo

lemma kept (a : Script P bg p l) (b : PrefixOK P ch C₀) (f : Frame p q)
    (e : PairId A.n) (m : e ∈ H.edgeSet) (h : e ∈ P.marked (nu bg)) :
    e ∈ retained H q.tree := by
  rw [← H.image_coe_edgeSet_coe] at m
  obtain ⟨u,t,rfl⟩ := m
  have y : u ∈ q.order.forest.edgeSet := by
    rw [f.forest,PinLedger.Plan.U,edgeSet_deleteEdges]
    exact ⟨t,keep_mark a b h⟩
  exact Finset.mem_image.mpr ⟨u,SimpleGraph.mem_edgeFinset.mpr (edgeSet_mono f.below y),rfl⟩

def marks (P : Trial A) (bg : Background) (H : Full A.n) :=
  H.edgeSet ∩ (P.marked (nu bg) : Set (PairId A.n))

lemma rank_identity (a : Script P bg p l) (b : PrefixOK P ch C₀) (f : Frame p q) :
    Pins.rankH (P.marked (nu bg)) H = FirstEquality.rank q (marks P bg H) := by
  rw [tax_split f.within (f.isTree a.valid) _ (kept a b f), FirstEquality.rank,taxCount]
  congr 2
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,discounted,id_eq,tagged,
    Set.notMem_empty,not_false_eq_true,and_true]
  refine ⟨fun h => ⟨?_,mem_label f.within i,h⟩,fun h => h.2.2⟩
  apply not_not.mpr
  rw [f.forest,PinLedger.Plan.U,edgeSet_deleteEdges]
  exact ⟨edgeSet_mono f.within i.property, keep_mark a b h⟩

end
end NewtonI.Plain

