-- Adapted from CoulombR3/Section3/SpreadLine.lean for Newton-I §8.7.
import NewtonI.Spread.Trip
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {S : Finset (Sym2 V)} {u v z : V} {e f : Sym2 V} {c t : Sym2 V → ℝ}
    {tree : D.IsTree}
open Reduction.Blocks

variable {y : V}
def line (tree : D.IsTree) (u v x : V) := s(x,stem tree u v x)

lemma line_start (tree : D.IsTree) (u v : V) : line tree u v u = s(u,v) := by
  rw [line,begin_stem]

lemma line_step {p : D.Walk u v} {i : ℕ} (h : p.length = D.dist u v) (b : i < p.length) :
    line tree u v (p.getVert (i+1)) = link p i := by
  rw [line,stem_step p h b,Sym2.eq_swap]; rfl

lemma in_rim {l : 2 ≤ D.dist u v} : e ∈ ringOf tree s(u,v) ↔ ∃ i ∈ (roundTrip tree u v l).rim, line tree u v i = e := by
  let p := treePath D tree u v
  have h : p.length = D.dist u v := treePath_length ..
  rw [ring_mk]
  change e ∈ insert s(u,v) p.edges.toFinset ↔ ∃ i ∈ p.support.toFinset, line tree u v i = e
  simp only [Finset.mem_insert,List.mem_toFinset]
  constructor
  · rintro (rfl|m)
    · exact ⟨u,p.start_mem_support,line_start ..⟩
    obtain ⟨i,b,rfl⟩ := link_of_mem m
    exact ⟨_,p.getVert_mem_support _,line_step h b⟩
  rintro ⟨i,m,rfl⟩
  obtain ⟨j,rfl,b⟩ := Walk.mem_support_iff_exists_getVert.mp m
  cases j with
  | zero => exact .inl (by rw [Walk.getVert_zero,line_start])
  | succ j =>
    right
    rw [line_step h b]
    exact List.mem_toFinset.mp (link_mem p b)

def joined (tree : D.IsTree) (u v : V) : {y : V // y ≠ u} → D.edgeSet :=
  fun i => ⟨line tree u v i, stem_edge tree u v _ i.2⟩

lemma onto (tree : D.IsTree) (u v : V) : Surjective (joined tree u v) := by
  rintro ⟨e,m⟩
  induction e using Sym2.inductionOn with
  | _ i j =>
    have h : D.Adj i j := m
    rcases tree.dist_eq_dist_add_one_of_adj u h with g|g
    · obtain ⟨a,b⟩ := stem_unique tree u v h g
      exact ⟨⟨i,a⟩,Subtype.ext (congrArg (fun y => s(i,y)) b)⟩
    obtain ⟨a,b⟩ := stem_unique tree u v h.symm g
    exact ⟨⟨j,a⟩,Subtype.ext ((congrArg (fun y => s(j,y)) b).trans Sym2.eq_swap)⟩

def lane (tree : D.IsTree) (u v : V) : {y : V // y ≠ u} ≃ D.edgeSet :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto tree u v,by
    have h := tree.ncard_edgeSet_add_one
    rw [← Nat.card_coe_set_eq,← Fintype.card_eq_nat_card,← Fintype.card_eq_nat_card] at h
    rw [Fintype.card_subtype_compl (· = u)]
    rw [show Fintype.card {i : V // i = u} = 1 by simp]
    omega⟩)

end
end NewtonI.Spread
