import NewtonI.Seed.Growth
import CoulombR3.Section3.SeedWrite
import CoulombR3.Section3.SeedLift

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

/-- One cost-minimising cycle per omitted edge suffices for every stage,
since the span bill does not depend on the stage. -/
def candidate (P : Trial A) (bg : Background) (H : Full A.n) (U : SimpleGraph H.verts)
    (e : Sym2 H.verts) (T : Finset (Sym2 H.verts)) : Prop :=
  e ∈ T ∧ loopSet H.coe T ∧ T.card ≤ (pinLimits bg).k ∧
    (∀ f ∈ T, f ≠ e → f ∈ U.edgeSet ∧ SyncPin.W P H e ≤ SyncPin.W P H f)

def bill (P : Trial A) (H : Full A.n) (e : Sym2 H.verts) (T : Finset (Sym2 H.verts)) :=
  if m : e ∈ T then cycleSpan (SyncPin.clocks P H) T ⟨e,m⟩ * SyncPin.W P H e else 0

lemma pick_cycle (P : Trial A) (bg : Background) (H : Full A.n) (U : SimpleGraph H.verts)
    (e : Sym2 H.verts) :
    ∃ T : Finset (Sym2 H.verts), T.card ≤ (pinLimits bg).k ∧ (↑T : Set _) ⊆ U.edgeSet ∧
      ∀ a S, candidate P bg H U e S → P.N^(-a : ℝ) < SyncPin.W P H e →
        bill P H e S ≤ P.N^(-(2*a)) →
        ∃ D, SyncPin.Chord P H D e a ∧ D.card ≤ (pinLimits bg).k ∧ D.erase e ⊆ T := by
  let F := Finset.univ.filter (candidate P bg H U e)
  by_cases h : F.Nonempty
  · obtain ⟨T,t,m⟩ := Finset.exists_min_image F (bill P H e) h
    obtain ⟨me,c,l,p⟩ := (Finset.mem_filter.mp t).2
    refine ⟨T.erase e,(Finset.card_le_card (Finset.erase_subset _ _)).trans l,?_,?_⟩
    · intro f hf
      obtain ⟨n,b⟩ := Finset.mem_erase.mp hf
      exact (p f b n).1
    intro a S s heavy bound
    have u := (m S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩)).trans bound
    rw [bill,dite_eq_left me] at u
    refine ⟨T,⟨me,c,heavy,?_,u⟩,l,Finset.Subset.refl _⟩
    intro f hf
    by_cases k : f = e
    · exact k ▸ le_rfl
    exact (p f hf k).2
  exact ⟨∅,by simp,by simp,fun _ S s => (h ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s⟩⟩).elim⟩

abbrev leftover (H : Full A.n) (L : List (Sym2 H.verts)) := H.coe.deleteEdges {e | e ∈ L}

lemma outside_list {e : Sym2 H.verts} {T : Finset (Sym2 H.verts)}
    (ac : (leftover H L₀).IsAcyclic) (cy : loopSet H.coe T)
    (use : ∀ f ∈ T, f ≠ e → f ∈ (leftover H L₀).edgeSet) : e ∈ L₀ := by
  obtain ⟨v,p,c,rfl⟩ := cy
  by_contra h
  have keep : ∀ f ∈ p.edges, f ∈ (leftover H L₀).edgeSet := by
    intro f m
    by_cases k : f = e
    · subst f
      rw [leftover,edgeSet_deleteEdges]
      exact ⟨p.edges_subset_edgeSet m,h⟩
    letI : DecidableEq H.verts := fun a b => Classical.propDecidable (a = b)
    exact use f (List.mem_toFinset.mpr m) k
  exact ac (p.transfer _ keep) (c.transfer _)

lemma export_paths (P : Trial A) (bg : Background) (H : Full A.n) (r : ℕ)
    (M : SimpleGraph H.verts) (L : List (Sym2 H.verts)) (ρ : H.verts → H.verts)
    (ac : (leftover H L).IsAcyclic) :
    ∃ T : Finset (Sym2 H.verts), T.card ≤ L.length * (pinLimits bg).k ∧
      (↑T : Set _) ⊆ (leftover H L).edgeSet ∧
      Replay.Export H.coe (leftover H L) id (SyncPin.W P H) (SyncPin.clocks P H)
        P.N (pinA bg r) (pinLimits bg).k (pinRates P bg ⟨r,M,L,ρ,T⟩) := by
  choose path size sub h using pick_cycle P bg H (leftover H L)
  refine ⟨L.toFinset.biUnion path,?_,?_,⟨fun e => by rw [Sym2.map_id];rfl,?_⟩⟩
  · exact (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ (fun e _ => size e)).trans
      (by rw [smul_eq_mul];exact Nat.mul_le_mul_right _ (List.toFinset_card_le L))))
  · intro f hf
    obtain ⟨e,_,m⟩ := Finset.mem_biUnion.mp hf
    exact sub e m
  intro i e T m cy heavy lt sp len
  rw [Sym2.map_id]
  have a := outside_list ac cy (e:=e) (fun f b n => (lt f b n).1)
  obtain ⟨S,c,u,d⟩ := h e (pinA bg r i) T ⟨m,cy,len,lt⟩ heavy (by rw [bill,dite_eq_left m];exact sp)
  exact ⟨S,c,u,fun f hf => Finset.mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr a,d hf⟩⟩

end
end NewtonI.Seed

