import NewtonI.Coordinates.Field
import NewtonI.Outside.Compare

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {x y : State n} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open Sync Exterior PinMoment
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {D : Orbit.Path (P.commonTime Q) (Op (State A.n))} {L : Layout V}
    {i : V} {j : Fin A.n} {x : R3} {u t r Y : ℝ} {g : Force (P.commonTime Q) V}

def ExternalRows (T : Twin P Q) (V : Set (Fin A.n)) (D : Orbit.Path (P.commonTime Q) (Op (State A.n))) :=
  ∀ s y j, j ∉ V → D s y j = T.whole s y j

lemma ExternalRows.stage (h : ExternalRows T V D) (g : Force (P.commonTime Q) V) (r : ℝ) :
    ExternalRows T V (stage D (boost g) r) := by
  intro s y j n
  change (D s y + r • boost g s y) j = _
  rw [Pi.add_apply,Pi.smul_apply,h s y j n,boost_off _ _ _ n,smul_zero,add_zero]

lemma external_base (T : Twin P Q) (S : Finset (Sym2 V)) : ExternalRows T V (T.base S) :=
  fun _ x _ h => T.base_out _ h x

lemma exterior_zero (hu : L.off (P.commonTime Q) u) (i : V) (x : R3) (h : j ∉ V) :
    L.column T.ha D u i x 0 j = 0 := by
  unfold Layout.column
  have ht : (0:ℝ) ∈ P.commonSet Q := ⟨le_rfl,T.ha⟩
  rw [L.green_eq T.ha D _ ht (Ioo_subset_Icc_self hu.1),intervalIntegral.integral_same,add_zero,
    impulse,ite_eq_right hu.1.1.not_ge,add_zero,put_off _ h]

lemma exterior_eq (hu : L.off (P.commonTime Q) u) (i : V) (x : R3) (h : j ∉ V) :
    Prim (P.commonTime Q) (fun v => L.column T.ha D u i x v j)
      (fun v => curve T.ha D v (L.column T.ha D u i x v) j) := by
  let z := L.column T.ha D u i x
  have a : (0:ℝ) ∈ P.commonSet Q := ⟨le_rfl,T.ha⟩
  have w t (ht : t ∈ P.commonSet Q) := L.part T.ha D u i x a ht
  let f : State A.n →L[ℝ] PhasePoint := ContinuousLinearMap.proj j
  have b := w (P.commonTime Q) ⟨T.ha,le_rfl⟩
  refine ⟨⟨f.integrable_comp b.1,f.integrable_comp b.2⟩,?_⟩
  intro t ht
  change f (z t) - f (z 0) = ∫ v in (0:ℝ)..t, f (curve T.ha D v (z v))
  have no s : f (impulse (fire i x) s u) = 0 := by
    unfold impulse
    split
    · change fire i x j = _
      rw [fire_apply,ite_eq_right (show j ≠ i.val from fun e => h (e.symm ▸ i.property))]; rfl
    exact map_zero _
  rw [← map_sub,L.law T.ha D (Ioo_subset_Icc_self hu.1) i x a ht,map_add,map_sub,no,no,sub_zero,
    zero_add,f.intervalIntegral_comp_comm (w _ ht)]


lemma position_meas (T : Twin P Q) (D : Orbit.Path (P.commonTime Q) (Op (State A.n)))
    (L : Layout V) (i : V) (x : R3) (j : Fin A.n) (u : ℝ) :
    Measurable (fun t => pos j (L.column T.ha D u i x t)) := by
  let z := fire i x
  have m : Measurable (fun t => kick T.ha D t u z) := by
    have k : Continuous (fun t => step T.ha D t u z) :=
      (evo_cont T.ha D).clm_apply (continuous_const (y:=back T.ha D u z))
    have eq : (fun t => kick T.ha D t u z) = (fun t => if u ≤ t then step T.ha D t u z else 0) := by
      funext t
      unfold kick
      split <;> rfl
    rw [eq]
    exact Measurable.ite measurableSet_Ici k.measurable measurable_const
  have n : Continuous (fun t => Layout.forward T.ha D t (L.adjust T.ha D u z)) :=
    (evo_cont T.ha D).clm_apply (continuous_const (y:=put V (L.adjust T.ha D u z)))
  exact (pos j).continuous.measurable.comp (m.sub n.measurable)

lemma external_motion (h : ExternalRows T V D) (hu : L.off (P.commonTime Q) u)
    (i : V) (x : R3) (hj : j ∉ V) :
    let z := L.column T.ha D u i x
    Linear.Motion (P.commonTime Q) (fun t => pos j (z t)) (fun t => vel j (z t))
      (fun t => ∑ l, if j = l then 0 else P.signed Q (P.label s(j,l)) t (pos j (z t)-pos l (z t))) := by
  let z := L.column T.ha D u i x
  let f (t : ℝ) := ∑ l : Fin A.n, if j = l then 0 else
    P.signed Q (P.label s(j,l)) t (pos j (z t)-pos l (z t))
  have q := exterior_eq (T:=T) (D:=D) hu i x hj
  have z0 : z 0 j = 0 := exterior_zero (T:=T) hu i x hj
  have v : Prim (P.commonTime Q) (fun t => vel j (z t)) f := by
    refine (q.map (ContinuousLinearMap.snd ℝ R3 R3)).congr T.ha ?_
    intro t ht
    change (curve T.ha D t (z t) j).2 = _
    have a := Ioc_subset_Icc_self ht
    rw [at_curve T.ha _ a,h _ _ _ hj,T.whole_val]
    dsimp only [f]
    refine Finset.sum_congr rfl ?_
    intro l _
    by_cases b : j = l
    · subst l; simp [CoulombR3.Section2.Particles.diff]
    rw [ite_eq_right b, T.block_val b]
    rfl
  have p : Prim (P.commonTime Q) (fun t => pos j (z t)) (fun t => vel j (z t)) := by
    refine (q.map (ContinuousLinearMap.fst ℝ R3 R3)).congr T.ha ?_
    intro t _
    change (D _ _ j).1 = vel j (z t)
    rw [h _ _ _ hj,T.whole_val]; rfl
  refine ⟨p.cont,v.cont,(intervalIntegrable_iff_integrableOn_Icc_of_le T.ha).mp v.int,?_,?_⟩
  · intro t ht
    simpa only [show pos j (z 0) = 0 from congrArg Prod.fst z0,sub_zero,
      intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc] using p.eq t ht
  intro t ht
  simpa only [show vel j (z 0) = 0 from congrArg Prod.snd z0,sub_zero,
    intervalIntegral.integral_of_le ht.1,integral_Icc_eq_integral_Ioc] using v.eq t ht

lemma external_rescale (h : ExternalRows T V D) (hu : L.off (P.commonTime Q) u)
    (i : V) (x : R3) (hj : j ∉ V) (c : ℝ) :
    let z := L.column T.ha D u i x
    Linear.Motion (P.commonTime Q) (fun t => c • pos j (z t)) (fun t => c • vel j (z t))
      (fun t => ∑ l, if j = l then 0 else
        P.signed Q (P.label s(j,l)) t (c • pos j (z t)-c • pos l (z t))) := by
  refine ((external_motion h hu i x hj).project (c • ContinuousLinearMap.id ℝ R3)).congr ?_
  intro t _
  let z := L.column T.ha D u i x
  change c • (∑ l : Fin A.n, if j = l then 0 else
    P.signed Q (P.label s(j,l)) t (pos j (z t)-pos l (z t))) = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  split <;> simp [z,← smul_sub]
end
end NewtonI.Coordinates

