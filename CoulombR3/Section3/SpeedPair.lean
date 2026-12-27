import CoulombR3.Section3.SpeedAlarm
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ}  {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open PrefixMass
variable {e f : LocalEdge P} {p : LocalTestParams} {Q h ρ : ℝ}
    (tr : Stop.Track B A P)

def name (e : LocalEdge P) := s(e.left,e.right)

lemma name_ne (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (h : e.Adj f) : name e ≠ name f :=
  fun a => h.1 ((labels_inverse hn hc e).symm.trans
    ((congrArg (labels hn hc) a).trans (labels_inverse hn hc f)))

lemma name_cost (B : ExtendedBackground) (A : ℝ) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (e : LocalEdge P) :
    Section3.total B A (labels hn hc) (name e) = Section3.weight B A e := by
  rw [Section3.total,name,labels_inverse]

lemma pair_seed (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (adj : e.Adj f)
    (k : ℕ) (d : ℝ) (dp : 0 ≤ d) (du : d ≤ 6/5)
    (a : (n:ℝ)^(-d) ≤ Section3.weight B A e)
    (b : (n:ℝ)^(-d) ≤ Section3.weight B A f)
    (big : 1 ≤ Section3.weight B A e ∨ 1 ≤ Section3.weight B A f) :
    ∃ I : Full n, Reduction.Seed n (Section3.total B A (labels hn hc)) k I ∧
      name e ∈ I.edgeSet ∧ name f ∈ I.edgeSet ∧ Reduction.loss n (Section3.total B A (labels hn hc)) I ≤ d := by
  obtain ⟨I,c,h⟩ := local_graph e f adj
  let w := Section3.total B A (labels hn hc)
  have eq : Reduction.edges I = {name e,name f} := h
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have lo (j) (m : j ∈ Reduction.edges I) : (n:ℝ)^(-d) ≤ w j := by
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · rwa [show w (name e) = _ from name_cost B A hn hc e]
    rwa [show w (name f) = _ from name_cost B A hn hc f]
  have t : ((Reduction.edges I).filter fun i => w i < 1).card ≤ 1 := by
    rw [eq]
    have u : 1 ≤ w (name e) ∨ 1 ≤ w (name f) := by
      unfold w; rw [name_cost,name_cost];exact big
    rcases u with u|u
    · exact le_trans (Finset.card_le_card (show _ ⊆ ({name f} : Finset _) from by
        intro i hi; simp at hi ⊢; grind)) (by simp)
    exact le_trans (Finset.card_le_card (show _ ⊆ ({name e} : Finset _) from by
      intro i hi; simp at hi ⊢; grind)) (by simp)
  have l : Reduction.loss n w I ≤ d := by simpa [Reduction.loss] using sparse_loss np dp _ lo t
  refine ⟨I,⟨c,fun i m => (Real.rpow_pos_of_pos (zero_lt_one.trans np) _).trans_le
    (lo i ((Set.Finite.mem_toFinset _).mpr m)),?_,l.trans du⟩,?_,?_,l⟩
  · rw [←card_edges,eq]
    exact (Finset.card_insert_le ..).trans (by simp)
  · apply (Set.Finite.mem_toFinset (Set.toFinite _)).mp
    change name e ∈ Reduction.edges I
    rw [eq];simp
  apply (Set.Finite.mem_toFinset (Set.toFinite _)).mp
  change name f ∈ Reduction.edges I
  rw [eq];simp

end
end CoulombR3.Section3.VelocityTest
