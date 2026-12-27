import CoulombR3.Section3.PinsRestrictions
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}


variable {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams}
  {A d M : ℝ} {e : LocalEdge P}

variable {g k b : ℕ} {ν : ℕ → ℝ}
  {F : Finset (Sym2 (Fin n))} {H : Full n}
  {f : Sym2 (Fin n) → LocalEdge P}

def actualF (f : Sym2 (Fin n) → LocalEdge P) (ν : ℕ → ℝ) :=
  Finset.univ.filter fun j => ¬ j.IsDiag ∧ (f j).initialScale ≤ upper P.N ν 0

lemma actualF_ambient :
    (actualF f ν : Set (Sym2 (Fin n))) ⊆ (⊤ : SimpleGraph (Fin n)).edgeSet :=
  fun _ h => by simpa using (Finset.mem_filter.mp h).2.1

lemma actualF_of_small (j) (h : j ∈ H.edgeSet) (hs : (f j).initialScale ≤ upper P.N ν 0) :
    j ∈ actualF f ν :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using H.edgeSet_subset h,hs⟩

theorem choose_gap {m : ℕ} (X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m))
    (rk : stampedRank (actualF f ν) X.1 < g) (s : Slots g ν d) (hn : 1 ≤ P.N) :
    ∃ i ≤ g, Gap X.1.sub (fun j => (f j).initialScale) P.N ν i :=
  gap_exists X.1.sub hn _ s (fun j hj => actualF_of_small j hj) (distinguished_small X rk)

theorem pay_windows (t : Timetable P B u p A d M) (s : Slots g ν d)
    {m : ℕ} (X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m))
    (rk : stampedRank (actualF f ν) X.1 < g)
    {r : Request n} (v : Valid B u p A f X.1.sub g k b ν r) :
    Windows X.1.sub (lawOf B A ∘ f) B.T (n:ℝ) (shifts g k b)
      (exceptions B u p A d ∘ f) (cut B u p A M f X.1.sub k ν r) := by
  obtain ⟨i,gap,count,sets⟩ := v
  constructor
  · intro j hj
    exact enough (t.law (f j)) (fun h => (sets j hj h).2.1) (t.tail (f j))
  let U := X.1.sub.edgeSet ∩ (actualF f ν : Set (Sym2 (Fin n)))
  let S := (Set.toFinite U).toFinset
  let R := loopSupport X.1.sub k
  have cnt : S.card < g := by
    unfold S
    rw [← Set.ncard_eq_toFinset_card]
    exact distinguished_small X rk
  refine ⟨r.prescribed ∪ R ∪ S,?_,?_⟩
  · unfold shifts
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add count (loopSupport_bound X rk k))) cnt.le)
  intro j hj no use x hx y hy
  simp only [Finset.mem_union,not_or] at no
  have notSync : ¬ governed B u p f X.1.sub k r j := fun h => no.1.2 h.2.1
  have hard : enforced B u A (f j) (ν r.slot) (j ∈ r.prescribed) := by
    by_contra hn
    simp only [no.1.1] at hn
    exact use (by simp [cut,restricted,no.1.1,notSync,hn])
  have n1 : 1 ≤ P.N := by linarith [t.large]
  have fast : upper P.N ν r.slot ≤ (f j).initialScale := by
    by_contra! small
    exact no.2 ((Set.Finite.mem_toFinset _).mpr ⟨hj,actualF_of_small j hj
      (small.le.trans (s.mono n1 (Nat.zero_le _) (by omega)))⟩)
  rw [← t.size]
  exact narrow t (s.d_lt (show r.slot ≤ g+1 by omega)).le fast hard.1
    (hard.2.resolve_left no.1.1) hx hy

theorem cut_spec {r : Request n} (v : Valid B u p A f H g k b ν r)
    {j} (hj : j ∈ H.edgeSet) {t} (ht : t ∈ cut B u p A M f H k ν r j) :
    (j ∈ r.prescribed → t ∈ r.target j) ∧
    (governed B u p f H k r j → t ∈ mid B A (f j)) ∧
    (enforced B u A (f j) (ν r.slot) (j ∈ r.prescribed) → t ∈ centralBand B u (f j) M) := by
  obtain ⟨a,b⟩ := ht
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · simpa only [ite_eq_left h] using a
  · by_cases m : j ∈ r.prescribed
    · exact (v.2.2.2 j hj m).2.2 h (by simpa [m] using a)
    simpa [m,h] using a
  simpa [h] using b


end
end CoulombR3.Section3.Pins
