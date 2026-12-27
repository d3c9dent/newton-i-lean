import NewtonI.Outside.Stop

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

namespace Scheme
variable (A : Scheme V) {ret : Bool} {z : ℝ≥0∞}

local notation "rk" => CoulombR3.Section3.exteriorRank

def heads (ret : Bool) (R : ℕ) : Network.Heads V :=
  fun _ E i z => ∃ (n : ℕ) (W : FullWalk V (n+1)),
    W.verts 0 = i ∧ A.Path ret E W z ∧ A.fits ret E W R

lemma begin_pos (h : A.Valid) (q : A.Limits R) : A.net.Start (A.heads false R) := by
  intro i hi e j hj
  obtain ⟨m,W,hw,hp,hr⟩ := A.grow h (A.empty i) hi (Finset.mem_filter.mp hj).2
  rw [one_mul] at hp
  exact ⟨m,W,hw,hp,q.grow (q.initial i false) (hr _)
    (fun hf => by simp [relative] at hf) (fun hf => by simp [relative] at hf)⟩

lemma begin_ret (h : A.Valid) (q : A.Limits R) : A.net.From (A.heads true R) := by
  intro e j hj
  obtain ⟨ho,i,hi,rfl⟩ := (Finset.mem_filter.mp hj).2
  have ne : (start i).verts 0 ≠ j := (show i ≠ j from fun he => ho (he ▸ hi))
  refine ⟨0,_,by simp [step],A.launch h hi ho ne,
    q.grow (q.initial i true) ?_ (fun _ => Or.inl (by ext <;> simp [ForceWalk.support])) ?_⟩
  · exact (step_rank A.r.F (A.root true) _ _ ne true).trans (Nat.add_le_add_left (by decide) _)
  · intro hrel
    have hd : A.deep = false := by
      simpa [relative] using (Bool.and_eq_true_iff.mp hrel).2
    have hp := A.launch h hi ho ne
    have hret : (true : Bool) = true := rfl
    obtain ⟨hF, hdis⟩ := hp.origin hret
    have hmeet : (A.r.H.verts ∩ (step (start i) j ne true).support.verts).Nonempty :=
      ⟨_, hF.1, (step (start i) j ne true).mem_support_verts_of_vert (by omega) _⟩
    have hc := (step (start i) j ne true).support_connected (by omega)
    rw [index, root, ite_eq_left hrel]
    exact extra_union (h.conn hd) hc hdis hmeet

lemma advance (h : A.Valid) (q : A.Limits R)
    (p : A.Path ret E W z) (f : A.live ret E W)
    (ho : W.verts 0 ∉ A.r.H.verts) (hj : j ∈ A.net.next (W.verts 0) e) :
    ∃ (m : ℕ) (U : FullWalk V (m+1)), U.verts 0 = j ∧
      A.Path ret (Fin.cons e E : Edges V (l+1)) U (z * A.net.pay (W.verts 0)) ∧
      A.fits ret (Fin.cons e E : Edges V (l+1)) U R := by
  obtain ⟨m,U,hu,hp,hr⟩ := A.grow h p ho (Finset.mem_filter.mp hj).2
  refine ⟨m,U,hu,hp,q.grow f (hr _) ?_ ?_⟩
  · intro hrel
    refine Or.inr ?_
    have hd : A.deep = false := by
      simpa [relative] using (Bool.and_eq_true_iff.mp hrel).2
    have hret : ret = true := by
      simpa [relative] using (Bool.and_eq_true_iff.mp hrel).1
    obtain ⟨hF, hdis⟩ := p.origin hret
    cases n with
    | zero => exact False.elim hF
    | succ n =>
      have hmeet : (A.r.H.verts ∩ W.support.verts).Nonempty :=
        ⟨_, hF.1, W.mem_support_verts_of_vert (Nat.succ_pos n) _⟩
      have hc := W.support_connected (Nat.succ_pos n)
      rw [index, root, ite_eq_left hrel]
      exact extra_union (h.conn hd) hc hdis hmeet
  · intro hrel
    have hd : A.deep = false := by
      simpa [relative] using (Bool.and_eq_true_iff.mp hrel).2
    have hret : ret = true := by
      simpa [relative] using (Bool.and_eq_true_iff.mp hrel).1
    obtain ⟨hF, hdis⟩ := hp.origin hret
    have hmeet : (A.r.H.verts ∩ U.support.verts).Nonempty :=
      ⟨_, hF.1, U.mem_support_verts_of_vert (Nat.succ_pos m) _⟩
    have hc := U.support_connected (Nat.succ_pos m)
    rw [index, root, ite_eq_left hrel]
    exact extra_union (h.conn hd) hc hdis hmeet

def EndCost (ret : Bool) (R : ℕ) (k : Kernel V) (s : ℝ) (y : ℝ≥0∞) (P : Bill V) :=
  ∀ {l n} {E : Edges V (l+1)} {W : FullWalk V (n+1)} {z},
    A.Path ret E W z → A.fits ret E W R →
    (¬ A.live ret E W ∨ W.verts 0 ∈ A.r.H.verts) →
      z * ((if W.verts 0 ∈ A.r.H.verts then 1 else y) * edgeWordWeight k s E) ≤ P _ E

theorem tree (h : A.Valid) (q : A.Limits R) {y : ℝ≥0∞} {P : Bill V}
    (u : A.EndCost ret R k s y P) : A.net.Tree k s y P (A.heads ret R) := by
  constructor
  rintro l E i z ⟨n,W,rfl,p,f⟩
  by_cases he : ¬ A.live ret E W ∨ W.verts 0 ∈ A.r.H.verts
  · exact .inl (u p f he)
  push Not at he
  exact .inr ⟨he.2,fun _ _ hj => A.advance h q p he.1 he.2 hj⟩

end Scheme

end
end NewtonI.Outside
