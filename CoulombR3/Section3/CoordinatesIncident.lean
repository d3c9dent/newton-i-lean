import CoulombR3.Section3.CoordinatesPiece
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

lemma K_nonneg (T : Twin P Q) (e : Sym2 (Fin n)) (_ht : t ∈ common P Q) :
    0 ≤ T.K e t := by unfold Twin.K sec secantKernel Repeat.radius GroupSystem.r; positivity

lemma K_cont (T : Twin P Q) (e : Sym2 (Fin n)) :
    ContinuousOn (T.K e) (common P Q) := T.copies.cont _ _

def neighbors (T : Twin P Q) (e : Sym2 (Fin n)) (t : ℝ) := ∑ j ∈ touching e, T.K j t

lemma neighbors_nn (T : Twin P Q) (e : Sym2 (Fin n)) (ht : t ∈ common P Q) :
    0 ≤ neighbors T e t := Finset.sum_nonneg fun _ _ => K_nonneg T _ ht

lemma neighbors_cont (T : Twin P Q) (e : Sym2 (Fin n)) :
    ContinuousOn (neighbors T e) (common P Q) :=
  continuousOn_finsetSum _ (fun j _ => K_cont T j)

lemma neighbors_integral (T : Twin P Q) (e : Sym2 (Fin n)) {W : Set ℝ} (h : W ⊆ common P Q) :
    (∫ t in W, neighbors T e t) = ∑ i ∈ touching e, charge
      (labels T.size T.l.one i) (labels T.size T.r.one i) W :=
  integral_finsetSum _ fun j _ => (K_cont T j).integrableOn_Icc.mono_set h

lemma incident {I : Type} (T : Twin P Q) (ht : t ∈ common P Q) {a b : Fin n} (ne : a ≠ b)
    (U : Finset I) (f : I → Fin n) (inj : Injective f) (k : I → R3)
    (y : 0 ≤ Y)
    (ok : ∀ m ∈ U, k m ≠ 0 →
      a ≠ f m ∧ b ≠ f m ∧ ‖k m‖ ≤ Y * T.K s(a,f m) t) :
    ‖∑ m ∈ U, k m‖ ≤ Y * neighbors T s(a,b) t := by
  let A := U.filter (fun m => k m ≠ 0)
  let g := fun m => s(a,f m)
  have sub : A.image g ⊆ touching s(a,b) := by
    intro e he
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a',b',_⟩ := ok m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,a,f m,ne.symm,a',Sym2.eq_swap,rfl,?_⟩
    intro e; rcases Sym2.eq_iff.mp e with eq|eq <;> grind
  have mono : InjOn g A := by
    intro i _ j _ e; apply inj
    rcases Sym2.eq_iff.mp e with h|h <;> grind
  have keep : (∑ m ∈ A, k m) = ∑ m ∈ U, k m := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro m h n
    exact Classical.byContradiction fun e => n (Finset.mem_filter.mpr ⟨h,e⟩)
  rw [← keep,neighbors,Finset.mul_sum]
  apply (norm_sum_le ..).trans
  have v := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => Y * T.K e t) sub
    (fun i _ _ => mul_nonneg y (K_nonneg T _ ht))
  rw [Finset.sum_image mono] at v
  exact (Finset.sum_le_sum (fun m h => (ok m (Finset.mem_filter.mp h).1
    (Finset.mem_filter.mp h).2).2.2)).trans v

end
end CoulombR3.Section3.Coordinates
