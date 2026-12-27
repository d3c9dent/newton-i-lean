import NewtonI.Branches.Draw

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Branches
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 Physical Physical.Trial Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {n : ℕ} {i j k x y : Fin n} {σ τ : Finset (Arm n)} {a b : Arm n}

def singles (S : Finset (Fin n)) : Finset (Arm n) := S.image Sum.inl
variable {S : Finset (Fin n)}

lemma legal (hi : i ∉ S) : IsArmFamily i (singles S) := by
  constructor
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact single.mpr (fun h => hi (h.symm ▸ hj))
  intro a ha b hb h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
  simpa [Arm.vertices] using (show j ≠ k from fun e => h (congrArg _ e))

def star (hi : i ∉ S) := draw (legal hi)
lemma star_size (hi : i ∉ S) : (star hi).edgeSet.ncard = S.card := by
  rw [star,draw_count,count (legal hi)]
  have eq : (singles S).biUnion Arm.vertices = S := by
    ext j
    simp [singles,Arm.vertices]
  rw [eq]

lemma star_edges (hi : i ∉ S) :
    (star hi).edgeSet = ↑(S.image (fun j => s(i,j))) := by
  rw [star,draw_edges]
  ext e
  simp [allLinks,singles,links,eq_comm]

lemma star_verts (hi : i ∉ S) : (star hi).verts = ↑(insert i S) := by
  ext j
  change j ∈ sites i (singles S) ↔ _
  simp [sites,singles,Arm.vertices]

lemma star_mem (hi : i ∉ S) :
    s(x,y) ∈ (star hi).edgeSet ↔ x = i ∧ y ∈ S ∨ y = i ∧ x ∈ S := by
  rw [star_edges]
  simp only [Finset.mem_coe,Finset.mem_image,Sym2.eq_iff]
  constructor
  · rintro ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .inl ⟨rfl,hj⟩
    exact .inr ⟨rfl,hj⟩
  rintro (⟨rfl,hy⟩|⟨rfl,hx⟩)
  · exact ⟨_,hy,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,hx,.inr ⟨rfl,rfl⟩⟩

end
end NewtonI.Branches
