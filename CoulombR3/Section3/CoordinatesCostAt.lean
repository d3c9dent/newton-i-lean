import CoulombR3.Section3.CoordinatesFreeImp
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
    {g h : Force a V} {η η' X Y : ℝ}
namespace Layout
variable {P P' : V → ℝ}
structure CostAt (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (g : Force a V) (P : V → ℝ) (η Y : ℝ) : Prop where
  column : ∀ u, L.off a u → ∀ i x, ‖x‖ ≤ 1 →
    (∫ t in Icc 0 a, mass ha g (L.column ha A u i x) t) ≤ P i + η*Y
  diagonal : ∃ e : ℝ → ℝ, IntegrableOn e (Icc 0 a) ∧ (∫ t in Icc 0 a, e t) ≤ η*Y ∧
    ∀ t, L.off a t → ∀ x : Signals V, (∀ i, ‖x i‖ ≤ 1) → L.focus ha A g t x ≤ e t

lemma CostAt.add (q : L.CostAt ha A g P η Y) (r : L.CostAt ha A h P' η' Y) :
    L.CostAt ha A (g+h) (P+P') (η+η') Y := by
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

lemma CostAt.zero (L : Layout V) (ha : 0 ≤ a) (A : Path a (Op (State n))) (Y : ℝ) :
    L.CostAt ha A 0 0 0 Y := by
  constructor
  · intros; simp [mass,curve]
  exact ⟨0,integrableOn_zero,by simp,by intros; simp [focus,curve]⟩

lemma CostAt.sum {ι : Type} (S : Finset ι) (f : ι → Force a V) (p : ι → V → ℝ) (e : ι → ℝ)
    (q : ∀ i ∈ S, L.CostAt ha A (f i) (p i) (e i) Y) :
    L.CostAt ha A (∑ i ∈ S, f i) (∑ i ∈ S, p i) (∑ i ∈ S, e i) Y := by
  induction S using Finset.induction_on with
  | empty => simpa using CostAt.zero L ha A Y
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (q i (Finset.mem_insert_self ..)).add (ih fun j hj => q j (Finset.mem_insert_of_mem hj))

lemma CostAt.toCost {B : ℝ} (q : L.CostAt ha A g P η Y) (h : ∀ i, P i ≤ B) :
    L.Cost ha A g B η Y :=
  ⟨fun u hu i x hx => (q.column u hu i x hx).trans (add_le_add_left (h i) _),q.diagonal⟩
end Layout

end
end CoulombR3.Section3.Coordinates
