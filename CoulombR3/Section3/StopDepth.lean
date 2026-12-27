import CoulombR3.Section3.StopArmTree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

variable {u : Fin n → Fin n → ℝ} {v : Sym2 (Fin n) → ℝ}
  {i j : Fin n} {a b : Arm n} {s t : Finset (Arm n)}

variable (h : IsArmFamily i s)
abbrev root (h : IsArmFamily i s) : (armTree h).verts := ⟨i,Finset.mem_insert_self ..⟩

include h
lemma depth (x : (armTree h).verts) :
    ∃ w : (armTree h).coe.Walk (root h) x, w.length ≤ 2 := by
  rcases x with ⟨x,m⟩
  rcases Finset.mem_insert.mp m with rfl|v
  · exact ⟨.nil,show 0 ≤ 2 from by decide⟩
  obtain ⟨a,b,t⟩ := Finset.mem_biUnion.mp v
  have z := joint_mem a
  let y : (armTree h).verts := ⟨joint a,Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨a,b,z⟩)⟩
  have q : (armTree h).coe.Adj (root h) y :=
    Finset.mem_biUnion.mpr ⟨a,b,joint_link i a⟩
  by_cases e : joint a = x
  · have u : y = ⟨x,m⟩ := Subtype.ext e
    rw [← u]
    exact ⟨.cons q .nil,by simp⟩
  have l : s(joint a,x) ∈ links i a := by
    rcases a with j|⟨j,k⟩
    · exact False.elim (e (Finset.mem_singleton.mp t).symm)
    rcases Finset.mem_insert.mp t with p|p
    · exact False.elim (e p.symm)
    rw [Finset.mem_singleton.mp p]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have u : (armTree h).coe.Adj y ⟨x,m⟩ := Finset.mem_biUnion.mpr ⟨a,b,l⟩
  exact ⟨.cons q (.cons u .nil),by simp⟩


lemma connected : (armTree h).Connected := by
  refine ⟨((armTree h).coe.connected_iff_exists_forall_reachable).mpr ⟨root h,fun x => ?_⟩⟩
  exact ⟨(depth h x).choose⟩

lemma ball (x : (armTree h).verts) : (armTree h).coe.dist (root h) x ≤ 2 := by
  obtain ⟨w,p⟩ := depth h x
  exact (SimpleGraph.dist_le w).trans p

omit h in
lemma family {L : ℝ} {H : Full n} (z : H.Connected) (a : H.coe.IsAcyclic)
    (o : H.verts) (d : ∀ x, H.coe.dist o x ≤ 2) (k : H.edgeSet.ncard ≤ 2*⌊L⌋₊) :
    H ∈ armFamily29 ⊤ o.val L := by
  simp only [armFamily29,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨z,a,⟨o.property,d⟩,k⟩

lemma arms_member {L : ℝ} (z : s.card ≤ ⌊L⌋₊) : armTree h ∈ armFamily29 ⊤ i L :=
  family (L:=L) (H:=armTree h) (connected h) (ac_of_card (connected h) (arms_card h).1) (root h) (ball h)
    ((arms_card h).2.trans (Nat.mul_le_mul_left 2 z))

end
end CoulombR3.Section3.Stop
