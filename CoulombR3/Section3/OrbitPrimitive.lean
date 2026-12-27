import CoulombR3.Section3.OrbitPaths
import CoulombR3.Section3.DiagonalMatrix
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
abbrev Seg (a : ℝ) := Icc (0:ℝ) a
abbrev Path (a : ℝ) (E : Type) [TopologicalSpace E] := C(Seg a,E)

def curve (ha : 0 ≤ a) (x : Path a E) : ℝ → E := fun t => x (projIcc 0 a ha t)

omit [CompleteSpace E] [NormedSpace ℝ E] in
lemma cont_curve (ha : 0 ≤ a) (x : Path a E) : Continuous (curve ha x) :=
  x.continuous.comp continuous_projIcc

omit [CompleteSpace E] [NormedSpace ℝ E] in
lemma at_curve (ha : 0 ≤ a) (x : Path a E) {t : ℝ} (h : t ∈ Icc 0 a) : curve ha x t = x ⟨t,h⟩ := by
  simp only [curve,projIcc_of_mem ha h]

def prim (ha : 0 ≤ a) (x : Path a E) : Path a E where
  toFun t := ∫ u in (0:ℝ)..t.val, curve ha x u
  continuous_toFun := by
    have i := (cont_curve ha x).intervalIntegrable (μ:=volume) 0 a
    have c := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
    exact continuousOn_iff_continuous_domRestrict.mp (c.mono Icc_subset_uIcc)

def linPrim (ha : 0 ≤ a) : Path a E →ₗ[ℝ] Path a E where
  toFun := prim ha
  map_add' := by
    intro x y
    ext t
    exact intervalIntegral.integral_add ((cont_curve ha x).intervalIntegrable 0 t.val)
      ((cont_curve ha y).intervalIntegrable 0 t.val)
  map_smul' := by
    intro d x
    ext t
    exact intervalIntegral.integral_smul d (curve ha x)

def volumePrim (ha : 0 ≤ a) : Path a E →L[ℝ] Path a E := by
  refine LinearMap.mkContinuous (E:=Path a E) (F:=Path a E) (σ:=RingHom.id ℝ) (linPrim ha) a ?_
  intro x
  rw [mul_comm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=t.val) (f:=curve ha x) (C:=‖x‖)
    (fun _ _ => x.norm_coe_le_norm _)).trans
  rw [sub_zero,abs_of_nonneg t.property.1]
  exact mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg x)

omit [CompleteSpace E] in
lemma vol_apply (ha : 0 ≤ a) (x : Path a E) (t : Seg a) :
    volumePrim ha x t = ∫ u in (0:ℝ)..t.val, curve ha x u := rfl

def linPart (ha : 0 ≤ a) (A : Path a (Op E)) : Op (Path a E) :=
  (volumePrim ha).comp (app A)

def residual (ha : 0 ≤ a) (A : Path a (Op E)) : Op (Path a E) :=
  ContinuousLinearMap.id ℝ _ - linPart ha A

end
end CoulombR3.Section3.Orbit
