import NewtonI.Branches.Links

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

lemma split_at_root (h : IsArmFamily i σ) (e : s(i,j) ∈ allLinks i σ) :
    Sum.inl j ∈ σ ∨ ∃ k, Sum.inr (j,k) ∈ σ := by
  obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp e
  rcases a with x|⟨x,y⟩
  · simp only [links,Finset.mem_singleton,Sym2.eq_iff] at he
    left
    have : j = x := by grind
    exact this.symm ▸ ha
  obtain ⟨hx,hy,_⟩ := double.mp (h.1 _ ha)
  simp only [links,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff] at he
  have : j = x := by grind
  exact .inr ⟨y,this.symm ▸ ha⟩

lemma split_away (hj : i ≠ j) (hk : i ≠ k) (e : s(j,k) ∈ allLinks i σ) :
    Sum.inr (j,k) ∈ σ ∨ Sum.inr (k,j) ∈ σ := by
  obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp e
  rcases a with x|⟨x,y⟩
  · simp only [links,Finset.mem_singleton,Sym2.eq_iff] at he
    grind
  simp only [links,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff] at he
  grind

lemma shared (h : IsArmFamily i σ) (ha : a ∈ σ) (hb : b ∈ σ) (xa : x ∈ a.vertices)
    (xb : x ∈ b.vertices) : a = b :=
  Classical.byContradiction fun ne => Finset.disjoint_left.mp (h.2 _ ha _ hb ne) xa xb

lemma recover_long (h : IsArmFamily i σ) (h' : IsArmFamily i τ)
    (eq : allLinks i σ = allLinks i τ) (hjk : Sum.inr (j,k) ∈ σ) :
    Sum.inr (j,k) ∈ τ := by
  obtain ⟨hj,hk,hn⟩ := double.mp (h.1 _ hjk)
  have he : s(j,k) ∈ allLinks i τ := eq ▸ Finset.mem_biUnion.mpr ⟨_,hjk,by simp [links]⟩
  have he' : s(i,j) ∈ allLinks i τ := eq ▸ Finset.mem_biUnion.mpr ⟨_,hjk,by simp [links]⟩
  rcases split_away hj hk he with t|t
  · exact t
  rcases split_at_root h' he' with u|⟨x,u⟩
  · have := shared (x:=j) h' u t (by simp [Arm.vertices]) (by simp [Arm.vertices])
    contradiction
  have := shared (x:=j) h' u t (by simp [Arm.vertices]) (by simp [Arm.vertices])
  exact False.elim (hn (Prod.mk.inj (Sum.inr.inj this)).1)

lemma recover (h : IsArmFamily i σ) (h' : IsArmFamily i τ)
    (eq : allLinks i σ = allLinks i τ) : σ ⊆ τ := by
  rintro (j|⟨j,k⟩) ha
  · have he : s(i,j) ∈ allLinks i τ := eq ▸ Finset.mem_biUnion.mpr ⟨_,ha,by simp [links]⟩
    rcases split_at_root h' he with hj|⟨k,hk⟩
    · exact hj
    have := shared (x:=j) h ha (recover_long h' h eq.symm hk)
      (by simp [Arm.vertices]) (by simp [Arm.vertices])
    contradiction
  exact recover_long h h' eq ha

lemma inject (h : IsArmFamily i σ) (h' : IsArmFamily i τ)
    (eq : allLinks i σ = allLinks i τ) : σ = τ :=
  Finset.Subset.antisymm (recover h h' eq) (recover h' h eq.symm)

end
end NewtonI.Branches
