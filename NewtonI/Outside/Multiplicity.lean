import NewtonI.Outside.Trace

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

def count (Reg : Set (Sym2 V)) (E : Edges V l) :=
  ∑ e, Route.extra E Reg e

omit [Fintype V] in
lemma missing (e : Sym2 V) (h : e ∉ Set.range E) : Route.occurs E e = 0 := by
  have he : ∀ i, E i ≠ e := fun i hi => h ⟨i,hi⟩
  simp [Route.occurs,he]

lemma count_sum (D : Finset (Sym2 V)) (hd : ∀ i, E i ∈ D) :
    count Reg E = ∑ e ∈ D, Route.extra E Reg e := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  have hn : e ∉ Set.range E := by rintro ⟨i,rfl⟩; exact he (hd i)
  simp [Route.extra,missing e hn]

lemma count_zero (Reg : Set (Sym2 V)) : count Reg (Fin.elim0 : Edges V 0) = 0 := by
  rw [count_sum ∅ (fun i => i.elim0),Finset.sum_empty]

lemma equiv_count (Reg : Set (Sym2 V)) (W : FullWalk V n) :
    count Reg W.edges = Route.repeats W Reg :=
  count_sum (Route.distinct W) (fun _ => Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)

omit [Fintype V] in
lemma reversed (e : Sym2 V) : Route.occurs (backwards W).edges e = Route.occurs W.edges e := by
  simp only [Route.occurs,Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Fintype.sum_equiv (Fin.revPerm (n:=n)) _ _ (fun _ => rfl)

omit [Fintype V] in
lemma Trace.same (h : Trace B E W) (he : e ∉ B) :
    Route.occurs E e = Route.occurs W.edges e := by
  obtain ⟨ι,hi,hw,hc⟩ := h.placed
  apply Finset.card_bij (fun j _ => ι j)
  · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hw j).trans (Finset.mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ heq => hi.injective heq
  intro p hp
  have hh := (Finset.mem_filter.mp hp).2
  obtain ⟨j,rfl⟩ := hc p (by rwa [hh])
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hw j).symm.trans hh⟩,rfl⟩

lemma Trace.repeat_eq (h : Trace B E W) (hs : Disjoint B Reg) :
    Route.repeats (backwards W) Reg = count Reg E := by
  rw [← equiv_count]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ Reg
  · rw [Route.extra,Route.extra,reversed,h.same (fun h => Set.disjoint_left.mp hs h he)]
  simp [Route.extra,he]

lemma Trace.extra_sum (h : Trace B E W) :
    count Reg E =
      ∑ e : Words.support (realPart W.support B),
        if e.val ∈ Reg then excess (Words.support (realPart W.support B)) E e else 0 := by
  rw [count_sum (Words.support (realPart W.support B))
    (fun i => (Set.Finite.mem_toFinset _).mpr (by rw [h.covers]; exact mem_range_self i))]
  rw [← Finset.sum_attach]
  rfl

end
end NewtonI.Outside
