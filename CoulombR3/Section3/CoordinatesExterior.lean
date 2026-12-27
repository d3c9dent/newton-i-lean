import CoulombR3.Section3.CoordinatesOutside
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


open Sync Exterior PinMoment
variable {P Q : GroupSystem n} {T : Twin P Q} {R : Rules (Fin n)}
    {D : Path (duration P Q) (Op (State n))} {L : Layout R.H.verts}
    {i : R.H.verts} {j : Fin n} {x : R3} {u t r Y α σ : ℝ} 

lemma ExternalRows.matrix (h : ExternalRows T R.H.verts D) (hu : L.off (duration P Q) u)
    (i : R.H.verts) (x : R3) :
    matrixEquation R (branch T) (duration P Q) (fun j t => pos j (L.column T.ha D u i x t)) := by
  intro j hj t ht
  let z := L.column T.ha D u i x
  have q := exterior_eq (T:=T) (D:=D) hu i x hj
  have z0 : z 0 j = 0 := exterior_zero (T:=T) hu i x hj
  have p : Prim (duration P Q) (fun v : ℝ => v) (fun _ => 1) :=
    ⟨intervalIntegrable_const,fun v _ => by simp⟩
  have v : Prim (duration P Q) (fun t => vel j (z t)) (fun s => vel j (curve T.ha T.whole s (z s))) := by
    refine (q.map (ContinuousLinearMap.snd ℝ R3 R3)).congr T.ha ?_
    intro v _
    change (D _ _ j).2 = (T.whole _ _ j).2
    rw [h _ _ _ hj]
  have m : Prim (duration P Q) (fun t => pos j (z t)) (fun s => (1:ℝ) • vel j (z s)) := by
    refine (q.map (ContinuousLinearMap.fst ℝ R3 R3)).congr T.ha ?_
    intro v _
    change (D _ _ j).1 = (1:ℝ) • vel j (z v)
    rw [h _ _ _ hj,T.whole_val,one_smul]; rfl
  have e := signed_position p v m rfl ht
  simp only [show pos j (z 0) = 0 from congrArg Prod.fst z0,show vel j (z 0) = 0 from
    congrArg Prod.snd z0,smul_zero,zero_add,branch_val] at e
  exact e.trans (by
    apply setIntegral_congr_fun measurableSet_Icc
    intro v _
    dsimp only [z]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    by_cases b : j = l <;> simp [b])

lemma matrix_scale {Z : Fin n → ℝ → R3} (h : matrixEquation R (branch T) (duration P Q) Z) (c : ℝ) :
    matrixEquation R (branch T) (duration P Q) (fun j t => c • Z j t) := by
  intro i hi t ht
  dsimp only
  rw [h i hi t ht,← integral_smul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v _
  dsimp only
  rw [smul_comm,Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [smul_add]

lemma exterior_cont (T : Twin P Q) (D : Path (duration P Q) (Op (State n)))
    (hu : L.off (duration P Q) u) (i : R.H.verts) (x : R3) (j : Fin n) (h : j ∉ R.H.verts) :
    ContinuousOn (fun t => pos j (L.column T.ha D u i x t)) (common P Q) :=
  ((exterior_eq (D:=D) (T:=T) hu i x h).map (ContinuousLinearMap.fst ℝ R3 R3)).cont

end
end CoulombR3.Section3.Coordinates
