import NewtonI.Outside.Multiplicity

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

omit [Fintype V] in
lemma push_count (e f : Sym2 V) (E : Edges V l) :
    Route.occurs (Fin.cons e E : Edges V (l+1)) f =
      (if e = f then 1 else 0) + Route.occurs E f := by
  simp only [Route.occurs,Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ]

lemma next_count (Reg : Set (Sym2 V)) (e : Sym2 V) (E : Edges V l) :
    count Reg (Fin.cons e E : Edges V (l+1)) ≤ count Reg E + 1 := by
  have he : 1 = ∑ f : Sym2 V, if e=f then (1:ℕ) else 0 := by simp
  unfold count
  conv_rhs => rhs; rw [he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  simp only [Route.extra,push_count]
  split_ifs <;> omega

lemma some_repeat (h : e ∈ repeats Reg W) : 1 ≤ count Reg W.edges := by
  obtain ⟨_,hr,hc⟩ := Finset.mem_filter.mp h
  apply le_trans _ (Finset.single_le_sum (f:=Route.extra W.edges Reg)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e))
  rw [Route.extra,ite_eq_left hr]
  change 2 ≤ Route.occurs W.edges e at hc
  omega

lemma Trace.repeat_plain (h : Trace B E W) (hs : Disjoint B Reg) :
    count Reg W.edges = count Reg E := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ Reg
  · rw [Route.extra,Route.extra,h.same (fun h => Set.disjoint_left.mp hs h he)]
  simp [Route.extra,he]

lemma Trace.word (h : Trace B E W)
    (ok : Route.Bounded (backwards W) Reg B R M)
    (hr : m ≤ count Reg E) :
    E ∈ letters (Words.support (realPart W.support B))
      (fun a => Allowed (realPart W.support B) W.support Reg B R M a)
        (enough (realPart W.support B) Reg m) l := by
  obtain ⟨ι,hi,ha,hc⟩ := h.placed
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_,?_⟩
  · refine ⟨_,backwards W,fun j => (ι j).rev,backwards_support W,ok,?_,.inr ?_,?_⟩
    · intro j; simp [backwards,ha]
    · exact Fin.rev_strictAnti.comp_strictMono hi
    intro p hp
    obtain ⟨i,he⟩ := hc p.rev hp
    exact ⟨i,by simp [he]⟩
  · intro i
    exact (Set.Finite.mem_toFinset _).mpr (by rw [h.covers]; exact mem_range_self i)
  · intro e
    have hi := (Set.Finite.mem_toFinset _).mp e.property
    rw [h.covers] at hi
    exact hi
  exact hr.trans_eq (h.extra_sum (Reg:=Reg))

end
end NewtonI.Outside
