import CoulombR3.Section3.CoordinatesInsert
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


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

lemma mass_add (ha : 0 ≤ a) (g h : Force a V) (z : ℝ → State n) (t : ℝ) :
    mass ha (g+h) z t ≤ mass ha g z t + mass ha h z t := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => norm_add_le ..)

lemma add_boost (g h : Force a V) : boost (g+h) = boost g + boost h := by
  apply ContinuousMap.ext
  intro t
  change ∑ i, rowForce i (g i t + h i t) =
    (∑ i, rowForce i (g i t)) + ∑ i, rowForce i (h i t)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact ContinuousLinearMap.ext (fun x => map_add (fire i) (g i t x) (h i t x))

lemma Accelerations.plus (a₁ : Accelerations g) (a₂ : Accelerations h) :
    Accelerations (g+h) := by
  intro i t x
  change g i t (fire i x) + h i t (fire i x) = 0
  rw [a₁,a₂,add_zero]

namespace Layout

lemma focus_add (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (g h : Force a V)
    (t : ℝ) (x : Signals V) :
    L.focus ha A (g+h) t x ≤ L.focus ha A g t x + L.focus ha A h t x := by
  unfold focus
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => norm_add_le ..)

lemma Cost.add (q : L.Cost ha A g P η Y) (r : L.Cost ha A h P' η' Y) :
    L.Cost ha A (g+h) (P+P') (η+η') Y := by
  constructor
  · intro u hu i x hx
    let z := L.column ha A u i x
    have w : IntegrableOn z (Icc 0 a) := L.green_int_time ha A u (fire i x)
    apply (integral_mono (mass_int ha (g+h) w) ((mass_int ha g w).add (mass_int ha h w))
      (mass_add ha g h z)).trans
    simp only [Pi.add_apply]
    rw [integral_add (mass_int ha g w) (mass_int ha h w)]
    exact (add_le_add (q.column u hu i x hx) (r.column u hu i x hx)).trans_eq (by ring)
  obtain ⟨f,if',tf,bf⟩ := q.diagonal
  obtain ⟨k,ik,tk,bk⟩ := r.diagonal
  refine ⟨f+k,if'.add ik,?_,fun t ht x hx => (focus_add ..).trans (add_le_add (bf t ht x hx)
    (bk t ht x hx))⟩
  simp only [Pi.add_apply]
  rw [integral_add if' ik,add_mul]
  exact add_le_add tf tk

lemma Cost.mono (q : L.Cost ha A g P η Y) (p : P ≤ P') (e : η ≤ η') (y : 0 ≤ Y) :
    L.Cost ha A g P' η' Y := by
  have v := mul_le_mul_of_nonneg_right e y
  obtain ⟨d,i,w,b⟩ := q.diagonal
  exact ⟨fun u h j x hx => (q.column u h j x hx).trans (add_le_add p v),d,i,w.trans v,b⟩

lemma Cost.zero (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (Y : ℝ) :
    L.Cost ha A 0 0 0 Y := by
  constructor
  · intros; simp [mass,curve]
  exact ⟨0,integrableOn_zero,by simp,by intros; simp [focus,curve]⟩

lemma Cost.sum {ι : Type} (S : Finset ι) (f : ι → Force a V) (p e : ι → ℝ)
    (q : ∀ i ∈ S, L.Cost ha A (f i) (p i) (e i) Y) :
    L.Cost ha A (∑ i ∈ S, f i) (∑ i ∈ S, p i) (∑ i ∈ S, e i) Y := by
  induction S using Finset.induction_on with
  | empty => simpa using Cost.zero L ha A Y
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (q i (Finset.mem_insert_self ..)).add (ih fun j hj => q j (Finset.mem_insert_of_mem hj))
end Layout

end
end CoulombR3.Section3.Coordinates
