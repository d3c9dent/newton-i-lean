import CoulombR3.Section3.OrbitPrimitive
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]


variable [CompleteSpace E] {a : ℝ}

omit [CompleteSpace E] in
theorem adapt (ha : 0 ≤ a) (A : Path a (Op E)) : Driver a (curve ha A) ‖A‖ :=
  ⟨ha,norm_nonneg A,(cont_curve ha A).stronglyMeasurable,fun _ _ => A.norm_coe_le_norm _⟩

omit [CompleteSpace E] in
lemma link (ha : 0 ≤ a) (A : Path a (Op E)) (g : Path a E) :
    (adapt ha A).step 0 g = linPart ha A g := by
  ext t
  change (0:E) + (∫ u in (0:ℝ)..t.val, curve ha A u ((adapt ha A).liftCurve g u)) = _
  rw [zero_add]
  rfl

def shift (ha : 0 ≤ a) (A : Path a (Op E)) (g x : Path a E) := g + linPart ha A x

omit [CompleteSpace E] in
lemma translate (ha : 0 ≤ a) (A : Path a (Op E)) (g x y : Path a E) (n : ℕ) :
    (shift ha A g)^[n] x - (shift ha A g)^[n] y =
      ((adapt ha A).step 0)^[n] x - ((adapt ha A).step 0)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',
      link,link,shift,shift,add_sub_add_left_eq_sub,← map_sub,ih,map_sub]

theorem exists_unique (ha : 0 ≤ a) (A : Path a (Op E)) (g : Path a E) :
    ∃! x, residual ha A x = g := by
  obtain ⟨n,L,c⟩ := (adapt ha A).contracting 0
  have cg : ContractingWith L (shift ha A g)^[n] := by
    refine ⟨c.1,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,translate,← dist_eq_norm]
    exact c.2.dist_le_mul x y
  have fixed (x) : residual ha A x = g ↔ IsFixedPt (shift ha A g) x := by
    change x - linPart ha A x = g ↔ g + linPart ha A x = x
    rw [sub_eq_iff_eq_add,eq_comm]
  refine ⟨_,(fixed _).mpr cg.isFixedPt_fixedPoint_iterate,?_⟩
  exact fun y hy => cg.fixedPoint_unique (((fixed y).mp hy).iterate n)

def inverse (ha : 0 ≤ a) (A : Path a (Op E)) : Path a E ≃L[ℝ] Path a E := by
  apply ContinuousLinearEquiv.ofBijective (residual ha A)
  · apply LinearMap.ker_eq_bot.mpr
    intro x y eq
    exact (exists_unique ha A (residual ha A y)).unique eq rfl
  · apply LinearMap.range_eq_top.mpr
    exact fun g => (exists_unique ha A g).exists

@[simp] lemma inverse_val (ha : 0 ≤ a) (A : Path a (Op E)) (x : Path a E) :
    inverse ha A x = x - volumePrim ha (app A x) := rfl

end
end CoulombR3.Section3.Orbit
