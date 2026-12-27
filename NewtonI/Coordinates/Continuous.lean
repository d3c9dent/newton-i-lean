import NewtonI.Coordinates.Twin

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
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

/-! The secant determinant extends across the closure of a set of
admissible initial data, as long as the two limiting flows exist through
the last sampled time. This avoids any choice of prefix as a function of
the initial data. -/
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma solve_continuous (ha : 0 ≤ a) :
    Continuous (solve (E:=E) ha) := by
  have cont : Continuous (fun A : Orbit.Path a (Op E) =>
      (inverse ha A).toContinuousLinearMap) := by
    change Continuous (Orbit.residual ha (E:=E))
    unfold Orbit.residual linPart
    exact continuous_const.sub (continuous_const.clm_comp app.continuous)
  have sym : Continuous (fun A : Orbit.Path a (Op E) =>
      (inverse ha A).symm.toContinuousLinearMap) := by
    simp_rw [← ContinuousLinearMap.inverse_equiv]
    exact continuous_iff_continuousAt.mpr fun A =>
      (contDiffAt_map_inverse (n:=1) (inverse ha A)).continuousAt.comp
      (f:=fun B : Orbit.Path a (Op E) => (inverse ha B).toContinuousLinearMap) (x:=A) cont.continuousAt
  exact sym.clm_comp continuous_const

def relMap (a : ℝ) (hn : 0 < (n:ℝ)) (z : State n × State n) : Orbit.Path a (Op (State n)) :=
  if h : z ∈ domain a ×ˢ domain a then coeff a hn h.1 h.2 else 0

lemma relMap_on (hn : 0 < (n:ℝ)) (z : State n × State n)
    (h : z ∈ domain a ×ˢ domain a) (t : Seg a) :
    relMap a hn z t = system (network (track a z.1 t) (track a z.2 t)) := by
  rw [relMap,dite_eq_left h]
  rfl

lemma relMap_cont (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) :
    ContinuousOn (relMap a hn) (domain a ×ˢ domain a) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  intro z hz
  have cx := ((smooth_track ha hn hz.1.1).1.continuousAt.comp (f:=fun w : (State n × State n) × Seg a => w.1.1) (x:=z)
    (continuous_fst.comp continuous_fst).continuousAt).eval (continuous_snd.continuousAt (x:=z))
  have cy := ((smooth_track ha hn hz.1.2).1.continuousAt.comp (f:=fun w : (State n × State n) × Seg a => w.1.2) (x:=z)
    (continuous_snd.comp continuous_fst).continuousAt).eval (continuous_snd.continuousAt (x:=z))
  have ex := track_mem a hn hz.1.1 (mem_univ z.2)
  have ey := track_mem a hn hz.1.2 (mem_univ z.2)
  exact (system_cont.continuousAt.comp ((network_cont hn ex ey).comp (x:=z)
    (f:=fun w : (State n × State n) × Seg a => (track a w.1.1 w.2,track a w.1.2 w.2))
    (cx.prodMk cy))).continuousWithinAt.congr (fun w hw => relMap_on hn _ hw.1 _) (relMap_on hn _ hz.1 _)

variable {W : Set (Fin n)}
def twodet (L : Layout W) (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) (z : State n × State n) :=
  |(L.matrix ha (relMap a hn z)).det|

lemma twodet_cont (L : Layout W) (ha : 0 ≤ a) (hn : 0 < (n:ℝ)) :
    ContinuousOn (twodet L ha hn) (domain a ×ˢ domain a) := by
  have h : Continuous (L.matrix ha) :=
    continuous_const.clm_comp ((solve_continuous ha).clm_comp continuous_const)
  exact (ContinuousLinearMap.continuous_det.comp_continuousOn
    (h.comp_continuousOn (relMap_cont ha hn))).abs
end
end NewtonI.Coordinates


