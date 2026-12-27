import CoulombR3.Section3.SpreadPotential
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

variable {S : Finset (Sym2 V)} {u v z : V} {e f : Sym2 V} {c t : Sym2 V → ℝ}
    {tree : D.IsTree}

lemma along (y : ℕ → ℝ) {i j : ℕ} (l : i ≤ j)
    (v : ∀ k, i ≤ k → k < j → y k = y (k+1)) : y i = y j := by
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ j l ih => exact (ih fun k a b => v k a (by omega)).trans (v j l (by omega))

def link (p : G.Walk u v) (i : ℕ) := s(p.getVert i,p.getVert (i+1))

lemma link_mem (p : G.Walk u v) {i : ℕ} (h : i < p.length) : link p i ∈ p.edges.toFinset := by
  have b : i < p.edges.length := by simpa using h
  exact List.mem_toFinset.mpr (by rw [link,←Walk.getElem_edges b]; exact List.getElem_mem b)

lemma link_of_mem {p : G.Walk u v} (h : e ∈ p.edges) :
    ∃ i < p.length, link p i = e := by
  obtain ⟨i,b,r⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,by simpa using b,(Walk.getElem_edges b).symm.trans r⟩

lemma consecutive {p : G.Walk u u} (cy : p.IsCycle) (h : Exact p.edges.toFinset c)
    {i : ℕ} (l : i+1 < p.length) : c (link p i) = c (link p (i+1)) := by
  let x (v : V) := if v = p.getVert (i+1) then (1:ℝ) else 0
  obtain ⟨y,Y⟩ := h x
  let b (k : ℕ) := y (p.getVert k)
  have e (k) (a : k < p.length) : b k - b (k+1) =
      c (link p k) * (x (p.getVert k)-x (p.getVert (k+1))) := Y _ _ (link_mem p a)
  have lo (k) (a : k ≤ i) : x (p.getVert k) = 0 :=
    ite_eq_right fun g => (by have := cy.getVert_injOn' (show k < p.length by omega) l g; omega)
  have hi (k) (a : i+2 ≤ k) (b : k ≤ p.length) : x (p.getVert k) = 0 :=
    ite_eq_right fun g => (by have := cy.getVert_injOn ⟨by omega,b⟩ ⟨by omega,l.le⟩ g; omega)
  have v : b 0 = b i := by
    apply along b (Nat.zero_le _)
    intro k _ a
    have q := e k (by omega)
    rw [lo k (by omega),lo (k+1) a] at q
    linarith
  have w : b (i+2) = b p.length := by
    apply along b l
    intro k m a
    have q := e k a
    rw [hi k m a.le,hi (k+1) (by omega) a] at q
    linarith
  have z : b p.length = b 0 := by simp [b]
  have r := e i (by omega)
  have s := e (i+1) l
  have one : x (p.getVert (i+1)) = 1 := by simp [x]
  rw [lo i le_rfl,one] at r
  rw [one,hi (i+2) le_rfl l] at s
  linarith

lemma constant (cy : loopSet G S) (h : Exact S c) (m : e ∈ S) (w : f ∈ S) :
    c e = c f := by
  obtain ⟨u,p,q,rfl⟩ := cy
  have h' : Exact p.edges.toFinset c := by
    convert h using 1
    ext; simp
  obtain ⟨i,b,rfl⟩ := link_of_mem (p:=p) (e:=e) (by simpa using m)
  obtain ⟨j,d,rfl⟩ := link_of_mem (p:=p) (e:=f) (by simpa using w)
  have q' (k) (a : k < p.length) : c (link p 0) = c (link p k) :=
    along (fun j => c (link p j)) (Nat.zero_le _) fun l _ v => consecutive q h' (by omega)
  exact (q' _ b).symm.trans (q' _ d)

end
end CoulombR3.Section3.Spread
