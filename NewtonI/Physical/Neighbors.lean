import NewtonI.Physical.Edge
import NewtonI.Weights.Profiles

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

open Edge
variable {e f : Edge A.n}

abbrev tiny (e : Edge A.n) := Edge.tiny P.x A.b e
def adjacentBinary (e : Edge A.n) := e.neighbors.filter P.tiny
lemma adjacent_iff : f ∈ P.adjacentBinary e ↔ e.Adj f ∧ P.tiny f := by
  rw [adjacentBinary,Finset.mem_filter,Edge.mem]

lemma matching_at (hp : P.Initial) (e : Edge A.n) (i : Fin A.n) :
    ((P.adjacentBinary e).filter (fun f => f.touch i)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
  exact Edge.unique hp.matching ha' hb' (P.adjacent_iff.mp ha).2 (P.adjacent_iff.mp hb).2

lemma matching_card (hp : P.Initial) (e : Edge A.n) : (P.adjacentBinary e).card ≤ 2 := by
  let E := P.adjacentBinary e
  let X (i : Fin A.n) := E.filter fun f => f.touch i
  have hs : E ⊆ X e.l ∪ X e.r := by
    intro f hf
    apply Finset.mem_union.mpr
    rcases (P.adjacent_iff.mp hf).1.2 with hl|hr
    · exact Or.inl (Finset.mem_filter.mpr ⟨hf,hl⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hf,hr⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (P.matching_at hp e e.l) (P.matching_at hp e e.r)))

lemma binary_empty (hp : P.Initial) (he : P.tiny e) : P.adjacentBinary e = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨ha,hb⟩ := P.adjacent_iff.mp hf
  obtain ⟨hne,i,h₁,h₂⟩ := Edge.adj_iff.mp ha
  exact hne (Edge.unique hp.matching h₁ h₂ he hb)

lemma valid (hp : P.Initial) (he : P.tiny e) : Binary.select e.l e.r P.x ∈ A.valid :=
  hp.valid e.l e.r e.ne he

abbrev profileIndex (e : Edge A.n) := {f // f ∈ P.adjacentBinary e}
abbrev profilePower (A : Cover.Family) := Binary.responsePower A.T A.H 0
abbrev profileConst (A : Cover.Family) := Binary.responseConstant A.T A.H 0

def profile (hp : P.Initial) (e : Edge A.n) (f : P.profileIndex e) :
    Transfer.Profile A.T A.b (profileConst A) (profilePower A) :=
  (A.profile (P.valid hp (P.adjacent_iff.mp f.property).2) (le_refl (0:ℝ))).choose

lemma profile_eq (hp : P.Initial) (e : Edge A.n) (f : P.profileIndex e) :
    (P.profile hp e f).Ω = A.Ω (Binary.select f.val.l f.val.r P.x) :=
  (A.profile (P.valid hp (P.adjacent_iff.mp f.property).2) (le_refl (0:ℝ))).choose_spec.1

def extra (hp : P.Initial) (c D : ℝ) (e : Edge A.n) : Extra (P.pulse e.ne) :=
  (P.pulse e.ne).physical c D (P.adjacentBinary e) (P.matching_card hp e) (P.profile hp e)

lemma extra_bound (hp : P.Initial) {c D : ℝ} (hD : (A.n:ℝ)^D ≤ A.b) (e : Edge A.n) :
    (P.extra hp c D e).R ≤ A.b^(2*profilePower A+3) :=
  (P.pulse e.ne).physical_cap c D _ (P.matching_card hp e) (P.profile hp e) A.large hD

def graph (hp : P.Initial) (c D : ℝ) : Local.Edges (Edge A.n) where
  n := A.n
  sample := P.sample
  path e := P.pulse e.ne
  same _ := rfl
  extra := P.extra hp c D
  τ e := P.τ e.l e.r
  nearest e := P.nearest e.l e.r
  minimal e := P.minimal e.l e.r
  neighbors e := e.neighbors

lemma adjacent_graph (hp : P.Initial) (c D : ℝ) :
    (P.graph hp c D).adj e f ↔ e.Adj f := Edge.mem

end Prefix

end
end NewtonI.Physical
