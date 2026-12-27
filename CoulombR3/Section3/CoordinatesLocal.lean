import CoulombR3.Section3.CoordinatesDescend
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

variable {M : SimpleGraph V} {i j : V} {u : ℝ}

lemma boost_val (g : Force a V) (t : Seg a) (x : State n) (i : Fin n) :
    boost g t x i = ∑ j, fire j (g j t x) i := by
  let w := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => PhasePoint) i).comp
    (ContinuousLinearMap.apply ℝ (State n) x)
  exact map_sum w (fun j => rowForce j (g j t)) _

lemma boost_on (g : Force a V) (t : Seg a) (x : State n) (i : V) :
    boost g t x i = (0,g i t x) := by
  rw [boost_val,Finset.sum_eq_single i]
  · simp [fire_apply]
  · intro j _ ne
    rw [fire_apply,ite_eq_right (show i.val ≠ j.val from fun e => ne (Subtype.ext e.symm))]
    rfl
  simp

lemma boost_off (g : Force a V) (t : Seg a) (x : State n) {i : Fin n} (hi : i ∉ V) :
    boost g t x i = 0 := by
  rw [boost_val]
  exact Finset.sum_eq_zero fun j _ => by
    rw [fire_apply,ite_eq_right (show i ≠ j.val from fun e => hi (e.symm ▸ j.property))]; rfl

def Internal (M : SimpleGraph V) (g : Force a V) := ∀ i t x,
    (∀ j : V, M.Reachable i j → pos j x = 0) → g i t x = 0

lemma Internal.acc (m : Internal M g) : Accelerations g := by
  intro i t v
  apply m
  intro j _
  change (fire i v j).1 = 0
  rw [fire_apply]

lemma Internal.separate (m : Internal M g) (f : Layout.Free V A) (r : ℝ) :
    Separate M (stage A (boost g) r) := by
  intro s i x h
  change (A s x + r • boost g s x) i = 0
  have eq (j) (u : M.Reachable i j) : pos j x = 0 := congrArg Prod.fst (h _ u)
  rw [Pi.add_apply,Pi.smul_apply,f,boost_on,m i s x eq,h i .rfl]
  simp

namespace Layout

lemma Rooted.no_trace {d : V → ℕ} (o : L.Rooted M d) (fit : L.Fits a)
    (reg : (L.matrix ha A).det ≠ 0) (sa : Separate M A) (m : Internal M g)
    (hu : u ∈ Icc 0 a) : L.diagonal ha A (boost g) u = 0 := by
  have v := L.trace_focus ha A g u (c:=0) (fun x _ => by
    unfold focus
    exact le_of_eq (Finset.sum_eq_zero fun i _ => by
      rw [at_curve ha _ hu,m _ _ _ (fun _ h => o.instant fit reg sa hu i (x i) h),norm_zero]))
  simpa using v

lemma Rooted.stationary {d : V → ℕ} (o : L.Rooted M d) (fit : L.Fits a)
    (f : Free V A) (m : Internal M g) (r : ℝ) (reg : (L.matrix ha (stage A (boost g) r)).det ≠ 0) :
    HasDerivAt (fun r => Real.log |(L.matrix ha (stage A (boost g) r)).det|) 0 r := by
  have q := (L.detformula ha fit A (boost g) (boost_trace m.acc) r reg).2
  rwa [setIntegral_congr_fun measurableSet_Icc
    (show EqOn (L.diagonal ha (stage A (boost g) r) (boost g)) (fun _ => 0) (Icc 0 a)
      from fun _ h => o.no_trace fit reg (m.separate f r) m h),integral_zero,neg_zero] at q

end Layout

end
end CoulombR3.Section3.Coordinates
