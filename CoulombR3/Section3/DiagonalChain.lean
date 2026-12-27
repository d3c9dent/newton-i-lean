import CoulombR3.Section3.DiagonalTransfer
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b t : ℝ} {f g F G : ℝ → E}

variable {s : ℝ} {J : Family V} {k : Kernel V} {r : Rules V}
  {N ε ν T : ℝ} {joint : Sym2 V → Prop}

def emptySlot (s : ℝ) : Slot s :=
  ⟨∅,MeasurableSet.empty,0,false,by simp [MapsTo]⟩

omit [CompleteSpace E] in
lemma prim_zero (f F : ℝ → E) : Prim 0 f F := by
  refine ⟨IntervalIntegrable.refl,?_⟩
  intro t ht
  simp only [Icc_self,mem_singleton_iff] at ht
  simp [ht]

def stationary (s : ℝ) (k : Kernel V) (x : E × E) : Run V E k s ∅ 0 x x :=
  ⟨fun _ => emptySlot s,0,fun _ => x.1,fun _ => x.2,0,0,le_rfl,rfl,by simp,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,by simp,prim_zero ..,prim_zero ..,prim_zero ..⟩

def totalTime (I : V → Trip s) (L : List V) := (L.map fun v => (I v).duration).sum

def ordered (R : V → Op (E × E)) : List V → Op (E × E)
  | [] => ContinuousLinearMap.id ℝ _
  | i :: L => (ordered R L).comp (R i)

def edgeList (D : V → Family V) : List V → Family V
  | [] => ∅
  | i :: L => D i ∪ edgeList D L

omit [Fintype V] in
lemma mem_list {D : V → Family V} {e : Sym2 V} {L : List V} :
    e ∈ edgeList D L ↔ ∃ i ∈ L, e ∈ D i := by
  induction L with
  | nil => simp [edgeList]
  | cons i L ih => simp [edgeList,ih]

variable {I : V → Trip s} {D : V → Family V} {A : V → Field V E}
  {R : V → Op (E × E)} {L : List V}

omit [Fintype V] in
lemma exists_ordered (bk : Limited k s)
    (cfg : ∀ i ∈ L, Coeff k s (D i) (A i)) (I : V → Trip s) :
    ∃ R : V → Op (E × E), ∀ i ∈ L, Transfer (I i) (D i) (A i) (R i) := by
  have ex (i) : ∃ R, i ∈ L → Transfer (I i) (D i) (A i) R := by
    by_cases m : i ∈ L
    · obtain ⟨U,p,_⟩ := transfer_exists_unique (cfg i m) bk (I i)
      exact ⟨U,fun _ => p⟩
    exact ⟨0,fun a => (m a).elim⟩
  choose R law using ex
  exact ⟨R,law⟩

omit [Fintype V] in
lemma chain_run (nodup : L.Nodup)
    (dis : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (D i) (D j))
    (cfg : ∀ i ∈ L, Coeff k s (D i) (A i))
    (trans : ∀ i ∈ L, Transfer (I i) (D i) (A i) (R i)) (x : E × E) :
    Nonempty (Run V E k s (edgeList D L) (totalTime I L) x (ordered R L x)) := by
  induction L generalizing x with
  | nil => exact ⟨stationary s k x⟩
  | cons i L ih =>
    have ne := List.nodup_cons.mp nodup
    have hi : i ∈ i::L := List.mem_cons_self
    have inj : ∀ j ∈ L, j ∈ i::L := fun _ => List.mem_cons_of_mem _
    have sep : Disjoint (D i) (edgeList D L) := by
      apply Finset.disjoint_left.mpr
      intro e he mem
      obtain ⟨j,hj,h⟩ := mem_list.mp mem
      exact Finset.disjoint_left.mp (dis i hi j (inj j hj) (by rintro rfl; exact ne.1 hj)) he h
    obtain ⟨run⟩ := ih ne.2 (fun u m v n => dis u (inj u m) v (inj v n))
      (fun u m => cfg u (inj u m)) (fun u m => trans u (inj u m)) (R i x)
    exact ⟨((trans i hi).run (cfg i hi) x).append run sep⟩

omit [Fintype V] in
lemma ordered_det [FiniteDimensional ℝ E]
    (trans : ∀ i ∈ L, Transfer (I i) (D i) (A i) (R i)) : (ordered R L).det = 1 := by
  induction L with
  | nil => exact LinearMap.det_id
  | cons i L ih =>
    have u := ih (fun j hj => trans j (List.mem_cons_of_mem _ hj))
    have v := (trans i List.mem_cons_self).det
    change LinearMap.det ((ordered R L).toLinearMap.comp (R i).toLinearMap) = 1
    rw [LinearMap.det_comp]
    exact (congrArg₂ (· * ·) u v).trans (one_mul _)

theorem Uniform.norm {i j : V} {P : (⊤ : SimpleGraph V).Walk i j} {m : ℝ}
    (p : Uniform r s T N ε ν k joint) (h : Along r J P) (hν : m = 0 ∨ m = ν)
    (inner : ∀ e ∈ J, e ∈ edges r.H → m = ν ∧ joint e)
    (hn : 0 ≤ N) {U : Op (E × E)} (ht : a ≤ T)
    (runs : ∀ x : E × E, Nonempty (Run V E k s J a x (U x))) :
    ‖U‖ ≤ N^(6*ε+3*m) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have f : ‖x.1‖ ≤ 1 := (norm_fst_le x).trans hx.le
  have g : ‖x.2‖ ≤ 1 := (norm_snd_le x).trans hx.le
  obtain ⟨q⟩ := runs x
  have bill := p h hν inner q.slot ht q.phase f g a ⟨q.pos,le_rfl⟩
  rw [q.finish.1,q.finish.2] at bill
  rw [Prod.norm_def]
  exact max_le (by linarith [norm_nonneg (U x).1,norm_nonneg (U x).2])
    (by linarith [norm_nonneg (U x).1,norm_nonneg (U x).2])

end
end CoulombR3.Section3.Diagonal
