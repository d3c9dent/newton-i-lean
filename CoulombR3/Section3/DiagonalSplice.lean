import CoulombR3.Section3.DiagonalPaper
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t : ℝ} {f g F G : ℝ → E}


def splice {α : Type} (a : ℝ) (f g : ℝ → α) (t : ℝ) := if t ≤ a then f t else g (t-a)

structure Prim (a : ℝ) (f F : ℝ → E) : Prop where
  int : IntervalIntegrable F volume 0 a
  eq : ∀ t ∈ Icc 0 a, f t - f 0 = ∫ u in (0:ℝ)..t, F u

lemma Prim.subint (p : Prim a f F) (ht : t ∈ Icc 0 a) : IntervalIntegrable F volume 0 t :=
  p.int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ht))

lemma Prim.cont (p : Prim a f F) : ContinuousOn f (Icc 0 a) := by
  have h := intervalIntegral.continuousOn_primitive_interval' p.int left_mem_uIcc
  apply ((h.mono Icc_subset_uIcc).add (continuousOn_const (c:=f 0))).congr
  intro t ht
  exact sub_eq_iff_eq_add.mp (p.eq t ht)

lemma Prim.congr (p : Prim a f F) (ha : 0 ≤ a) (h : EqOn F G (Ioc 0 a)) : Prim a f G := by
  refine ⟨p.int.congr (by rwa [uIoc_of_le ha]),?_⟩
  intro t ht
  rw [p.eq t ht]
  exact intervalIntegral.integral_congr_Ioo_of_le ht.1
    (fun u hu => h (show u ∈ Ioc 0 a from ⟨hu.1,hu.2.le.trans ht.2⟩))

lemma Prim.add_const (p : Prim a f F) (x : E) : Prim a (fun t => x+f t) F :=
  ⟨p.int,fun t h => by rw [← p.eq t h]; abel⟩

lemma splice_end {α : Type} {f g : ℝ → α} (hb : 0 ≤ b) (link : f a = g 0) :
    splice a f g (a+b) = g b := by
  rcases hb.eq_or_lt with h|h
  · subst b; simp [splice,link]
  simp [splice,show ¬ a+b ≤ a by linarith]

lemma Prim.append (p : Prim a f F) (q : Prim b g G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (link : f a = g 0) : Prim (a+b) (splice a f g) (splice a F G) := by
  have hi : IntervalIntegrable (splice a F G) volume 0 a := by
    apply p.int.congr
    rw [uIoc_of_le ha]
    intro t ht
    simp [splice,ht.2]
  have hj : IntervalIntegrable (splice a F G) volume a (a+b) := by
    have h := q.int.comp_sub_right a
    rw [zero_add,add_comm b] at h
    apply h.congr
    rw [uIoc_of_le (by linarith : a ≤ a+b)]
    intro t ht
    simp [splice,not_le.mpr ht.1]
  have first (u : ℝ) (hu : u ∈ Icc 0 a) :
      f u - f 0 = ∫ t in (0:ℝ)..u, splice a F G t := by
    rw [p.eq u hu]
    apply intervalIntegral.integral_congr_Ioo_of_le hu.1
    intro t ht
    simp [splice,ht.2.le.trans hu.2]
  refine ⟨hi.trans hj,?_⟩
  intro t ht
  have z : splice a f g 0 = f 0 := ite_eq_left ha
  rw [z]
  by_cases lt : t ≤ a
  · rw [show splice a f g t = f t from ite_eq_left lt]
    exact first t ⟨ht.1,lt⟩
  have at' := le_of_not_ge lt
  have j := hj.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (show t ∈ uIcc a (a+b) by rw [uIcc_of_le (by linarith : a ≤ a+b)]; exact ⟨at',ht.2⟩))
  have m : t-a ∈ Icc 0 b := ⟨sub_nonneg.mpr at', by linarith [ht.2]⟩
  have last : (∫ u in a..t, splice a F G u) = g (t-a) - g 0 := by
    rw [q.eq _ m,← sub_self a,← intervalIntegral.integral_comp_sub_right]
    apply intervalIntegral.integral_congr_Ioo_of_le at'
    intro u hu
    simp [splice, not_le.mpr hu.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi j,
    ← first a ⟨ha,le_rfl⟩,last,link,show splice a f g t = g (t-a) from ite_eq_right lt]
  abel

end
end CoulombR3.Section3.Diagonal
