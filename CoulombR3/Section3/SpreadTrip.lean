import CoulombR3.Section3.SpreadStem
import CoulombR3.Section3.SpreadRevolve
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
open Reduction.Blocks

variable {i j : ℕ}

def roundTrip (tree : D.IsTree) (u v : V) (len : 2 ≤ D.dist u v) : Loop V := by
  let p := treePath D tree u v
  have h : p.length = D.dist u v := treePath_length D tree u v
  let s := p.support.toFinset
  have edge (i) : p.getVert i ∈ s :=
    List.mem_toFinset.mpr (p.getVert_mem_support _)
  let a (i : ℕ) : s := ⟨p.getVert i,edge i⟩
  have cover (x : s) : ∃ i ≤ p.length, a i = x := by
    obtain ⟨i,e,b⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp x.2)
    exact ⟨i,b,Subtype.ext e⟩
  have keep (x : s) : stem tree u v x ∈ s := by
    obtain ⟨i,b,rfl⟩ := cover x
    cases i with
    | zero =>
      change stem tree u v (p.getVert 0) ∈ s
      rw [Walk.getVert_zero, begin_stem,←p.getVert_length]
      exact edge _
    | succ i =>
      change stem tree u v (p.getVert (i+1)) ∈ s
      rw [stem_step p h b]
      exact edge _
  let F (x : s) : s := ⟨_,keep x⟩
  have f (i) (l : i < p.length) : F (a (i+1)) = a i := Subtype.ext (stem_step p h l)
  have e : F (a 0) = a p.length := Subtype.ext (by
    change stem tree u v (p.getVert 0) = p.getVert p.length
    rw [Walk.getVert_zero,begin_stem,Walk.getVert_length])
  have m : Fintype.card s = p.length+1 := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup (treePath_isPath _ _ _ _).support_nodup,
      Walk.length_support]
  exact ⟨stem tree u v,s,revolve F a f e cover m (by omega),fun _ => rfl,
    stem_cut tree u v _ (by simp [s])⟩

end
end CoulombR3.Section3.Spread
