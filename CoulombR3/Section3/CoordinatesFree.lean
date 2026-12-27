import CoulombR3.Section3.CoordinatesTriangular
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

open Reduction.Blocks
variable {M : SimpleGraph V} {i j : V} {t u : ℝ}

namespace Layout

def Free (V : Set (Fin n)) (A : Path a (Op (State n))) :=
  ∀ s x (i : V), A s x i = ((x i).2,0)

lemma Free.evo (f : Free V A) (ha : 0 ≤ a) (x : State n) (i : V) {t} (ht : t ∈ Icc 0 a) :
    evolution ha A t x i = ((x i).1+t • (x i).2,(x i).2) := by
  let v := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n => PhasePoint) i.val
  let z := fun t => evolution ha A t x
  have c : Continuous (fun s => curve ha A s (z s)) :=
    (cont_curve ha A).clm_apply (cont_curve ha (solve ha A x))
  have eq (t) (h : t ∈ Icc 0 a) : z t i = x i + ∫ s in (0:ℝ)..t, ((z s i).2,(0:R3)) := by
    change v (evolution ha A t x) = _
    rw [evolves ha A x h,map_add,← v.intervalIntegral_comp_comm (c.intervalIntegrable _ _)]
    congr 1
    exact intervalIntegral.integral_congr fun _ _ => f _ _ i
  have vel (r) (h : r ∈ Icc 0 a) : (z r i).2 = (x i).2 := by
    rw [eq r h,Prod.snd_add]
    have w : Continuous (fun s => ((z s i).2,(0:R3))) := by
      have d : Continuous z := cont_curve ha (solve ha A x)
      fun_prop
    change (x i).2 + ContinuousLinearMap.snd ℝ R3 R3 (∫ s in (0:ℝ)..r, ((z s i).2,(0:R3))) = _
    rw [← (ContinuousLinearMap.snd ℝ R3 R3).intervalIntegral_comp_comm (w.intervalIntegrable _ _)]
    simp
  refine (eq t ht).trans ?_
  rw [intervalIntegral.integral_congr (g:=fun _ => ((x i).2,(0:R3))) (fun s hs => by
    rw [vel s (uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 a from ⟨le_rfl,ha⟩) ht hs)]),
    intervalIntegral.integral_const]
  simp
  exact Prod.ext rfl (add_zero _)

theorem Free.det (f : Free V A) (ha : 0 ≤ a) {d : V → ℕ} (ord : L.Earlier d) (fit : L.Fits a) :
    (L.matrix ha A).det = 1 := by
  have h : L.matrix ha A = (slide L.anchor).comp (L.partRow Finset.univ) := by
    apply ContinuousLinearMap.ext
    intro x
    funext i
    change L.sample ha (solve ha A (put V x)) i = slide L.anchor (L.partRow Finset.univ x) i
    have hi : L.anchor i ∈ Icc 0 a := ⟨le_max_right ..,fit i⟩
    rw [read L ha fit,slide_val,partRow_val,ite_eq_left (Finset.mem_univ _)]
    rw [← at_curve ha (solve ha A (put V x)) hi,← evolve]
    cases h : L.parent i with
    | none => rw [L.root h,L.root h,f.evo ha _ i hi]
    | some j =>
      rw [L.child h,L.child h,f.evo ha _ i hi,f.evo ha _ j hi]
      simp [smul_sub]
      abel
  rw [h,det_comp,slide_det,ord.part,one_mul]

end Layout

end
end CoulombR3.Section3.Coordinates
