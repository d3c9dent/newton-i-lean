import CoulombR3.Section3.CoordinatesEdges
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


open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
namespace Twin
variable (T : Twin P Q) {t : Seg (duration P Q)}
  {M : SimpleGraph V} {L : Layout V} {d : V → ℕ}

def whole := coeff (duration P Q) T.l.positive T.l.initial T.r.initial

lemma whole_val (t : Seg (duration P Q)) (x : State n) (i : Fin n) :
    T.whole t x i = ((x i).2, ∑ j, T.block i j t (diff x i j)) := by
  rw [whole,T.full]; rfl

def allRows (V : Set (Fin n)) : Force (duration P Q) V :=
  fun i => ⟨fun t => (vel i).comp (T.whole t),by fun_prop⟩

lemma allRows_val (i : V) (x : State n) :
    T.allRows V i t x = ∑ j, T.block i j t (diff x i j) :=
  congrArg Prod.snd (T.whole_val t x i)

def frame (V : Set (Fin n)) := T.whole - boost (T.allRows V)

lemma free (V : Set (Fin n)) : Layout.Free V (T.frame V) := by
  intro s x i
  change (T.whole s x - boost (T.allRows V) s x) i = _
  rw [Pi.sub_apply,boost_on,allRows_val,whole_val,Prod.mk_sub_mk,sub_self,sub_zero]

lemma frame_dynamic (V : Set (Fin n)) : Dynamic (T.frame V) := by
  intro s x i
  change ((T.whole s x - boost (T.allRows V) s x) i).1 = (x i).2
  rw [Pi.sub_apply,Prod.fst_sub,T.whole_val]
  by_cases h : i ∈ V
  · rw [show boost (T.allRows V) s x i = _ from boost_on _ _ _ ⟨i,h⟩]
    exact sub_zero _
  rw [boost_off _ _ _ h]; exact sub_zero _

lemma frame_out {i : Fin n} (hi : i ∉ V) (x : State n) :
    T.frame V t x i = T.whole t x i := by
  change (T.whole t x - boost (T.allRows V) t x) i = _
  rw [Pi.sub_apply,boost_off _ _ _ hi,sub_zero]

def outside (V : Set (Fin n)) := Finset.univ.filter fun i => i ∉ V

def wall (V : Set (Fin n)) : Force (duration P Q) V :=
  fun i => ⟨fun t => ∑ j ∈ outside V, (T.block i j t).comp (pos i),by fun_prop⟩

def feedback (V : Set (Fin n)) : Force (duration P Q) V :=
  fun i => ⟨fun t => ∑ j ∈ outside V, (T.block i j t).comp (-pos j),by fun_prop⟩

lemma wall_val (i : V) (x : State n) :
    T.wall V i t x = ∑ j ∈ outside V, T.block i j t (pos i x) := by
  simp only [wall,ContinuousMap.coe_mk,sum_apply,ContinuousLinearMap.comp_apply]

lemma feedback_val (i : V) (x : State n) :
    T.feedback V i t x = ∑ j ∈ outside V, -(T.block i j t (pos j x)) := by
  simp only [feedback,ContinuousMap.coe_mk,sum_apply,ContinuousLinearMap.comp_apply,neg_apply,map_neg]

lemma feedback_acc (V : Set (Fin n)) : Accelerations (T.feedback V) := by
  intro i t v
  rw [feedback_val]
  apply Finset.sum_eq_zero
  intro j _
  rw [show pos j (fire i v) = 0 from congrArg Prod.fst (fire_apply i v j),map_zero,neg_zero]
end Twin

end
end CoulombR3.Section3.Coordinates
