import CoulombR3.Section3.OrbitVolume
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


/-- A row operation carried by one set of rows and reading only disjoint
columns. This includes the negative-time shear and parent subtraction. -/
theorem shear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (U : F →L[ℝ] E)
    (L : E →L[ℝ] F) (h : ∀ x, L (U x) = 0) :
    (ContinuousLinearMap.id ℝ E + U.comp L).det = 1 := by
  let b := Module.finBasis ℝ E
  let c := Module.finBasis ℝ F
  have z : L.toLinearMap.comp U.toLinearMap = 0 := LinearMap.ext h
  change LinearMap.det (LinearMap.id + U.toLinearMap.comp L.toLinearMap) = 1
  rw [← LinearMap.det_toMatrix b, map_add,LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp _ c _,Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp,z,map_zero,add_zero,Matrix.det_one]

variable {V : Type} [Fintype V]
abbrev Phases (V : Type) := V → PhasePoint
abbrev Signals (V : Type) := V → R3

def drift (s : V → ℝ) : Signals V →L[ℝ] Phases V :=
  LinearMap.toContinuousLinearMap (show Signals V →ₗ[ℝ] Phases V from
  { toFun := fun v i => (s i • v i,0)
    map_add' := by intro x y; funext i; simp [smul_add]
    map_smul' := by intro r x; funext i; exact Prod.ext (smul_comm (s i) r (x i)) (smul_zero r).symm })

def velocity (V : Type) [Fintype V] : Phases V →L[ℝ] Signals V :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.proj i))

def slide (s : V → ℝ) : Op (Phases V) :=
  ContinuousLinearMap.id ℝ _ + (drift s).comp (velocity V)

lemma slide_val (s : V → ℝ) (x : Phases V) (i : V) :
    slide s x i = ((x i).1+s i • (x i).2,(x i).2) := by
  change x i + (s i • (x i).2,(0:R3)) = _
  exact Prod.ext rfl (add_zero _)

lemma slide_det (s : V → ℝ) : (slide s).det = 1 :=
  shear (drift s) (velocity V) (fun _ => rfl)

lemma slide_inj (s : V → ℝ) : Injective (slide s) :=
  det_inj _ ((slide_det s).trans_ne one_ne_zero)

end
end CoulombR3.Section3.Coordinates
