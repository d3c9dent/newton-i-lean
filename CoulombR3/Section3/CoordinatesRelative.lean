import CoulombR3.Section3.CoordinatesRest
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


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State n} {v : Seg (duration P Q)}

variable {W : Set ℝ} {Z : ℝ → State n} {q : ℝ}

lemma relative_position (d : Dynamic D) (hu : L.off (duration P Q) u) (i j l : V) (x : R3)
    (hs : s ∈ common P Q) (ht : t ∈ common P Q) :
    sep i j (L.column T.ha D u l x t) - sep i j (L.column T.ha D u l x s) =
      ∫ v in s..t, relative i j (L.column T.ha D u l x v) := by
  have iz : IntegrableOn (L.column T.ha D u l x) (common P Q) :=
    L.green_int_time T.ha D u (fire l x)
  have w (p : V) : IntegrableOn (fun v => vel p.val (L.column T.ha D u l x v)) (uIcc s t) volume :=
    (vel p.val).integrable_comp (iz.mono_set (uIcc_subset_Icc hs ht))
  simp only [sep,relative,sub_apply]
  rw [sub_sub_sub_comm,Layout.velocity_law d hu T.ha l x i hs ht,
    Layout.velocity_law d hu T.ha l x j hs ht,
    intervalIntegral.integral_sub (w i).intervalIntegrable (w j).intervalIntegrable]

lemma Layout.Link.miss (h : L.Link i j s) (hu : L.off a u) : u ≠ s := by
  rintro rfl
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hu.2 ⟨i,rfl⟩
  · exact hu.2 ⟨j,rfl⟩

lemma velocity_split (T : Twin P Q) (S U : Finset (Sym2 V)) (r : ℝ)
    (hu : L.off (duration P Q) u) (i j l : V) (x : R3)
    (hs : s ∈ common P Q) (hq : q ∈ common P Q) :
    let z := L.column T.ha (lastStage T S U r) u l x
    relative i j (z q) - relative i j (z s) - (∫ v in s..q, coupled T i j r v (z v)) =
      relative i j (impulse (fire l x) q u - impulse (fire l x) s u) +
      ∫ v in s..q, other T S U i j r v (z v) := by
  intro z
  let D := lastStage T S U r
  have iz : IntegrableOn z (common P Q) := L.green_int_time T.ha D u (fire l x)
  have a := (on_apply (coupled_cont T i j r).continuousOn iz).mono_set (uIcc_subset_Icc hs hq)
  have b := (on_apply (other_cont T S U i j r).continuousOn iz).mono_set (uIcc_subset_Icc hs hq)
  rw [← map_sub,L.law T.ha D (Ioo_subset_Icc_self hu.1) l x hs hq,map_add,
    ← (relative i j).intervalIntegral_comp_comm (L.part T.ha D u l x hs hq)]
  have eq (v) : relative i j (curve T.ha D v (z v)) =
      coupled T i j r v (z v) + other T S U i j r v (z v) := by
    unfold other
    rw [sub_apply,add_sub_cancel]; rfl
  change _ + (∫ v in s..q, relative i j (curve T.ha D v (z v))) - _ = _
  simp_rw [eq]
  rw [intervalIntegral.integral_add a.intervalIntegrable b.intervalIntegrable]
  abel

end
end CoulombR3.Section3.Coordinates
