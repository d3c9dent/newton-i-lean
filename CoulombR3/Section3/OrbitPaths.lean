import CoulombR3.Section3.DiagonalPicard
import CoulombR3.Section2.FiniteParticles
open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal
namespace CoulombR3.Section3.Orbit
open Section1 Section2 Section2.Particles Diagonal
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]



def tube (I : Type) [TopologicalSpace I] (s : Set E) := {g : C(I,E) | MapsTo g univ s}

omit [NormedSpace ℝ E] in
theorem open_tube {s : Set E} (hs : IsOpen s) : IsOpen (tube I s) :=
  ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hs

def act (f : E → F) (x : C(I,E)) : C(I,F) :=
  if h : Continuous (f ∘ x) then ⟨_,h⟩ else 0

omit [CompactSpace I] [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma act_apply {s : Set E} {f : E → F} (hf : ContinuousOn f s) {x : C(I,E)}
    (hx : x ∈ tube I s) (t : I) : act f x t = f (x t) := by
  have h : Continuous (f ∘ x) := hf.comp_continuous x.continuous (fun t => hx (mem_univ t))
  rw [act,dite_eq_left h]
  rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem continuous_act {s : Set E} {f : E → F} (hf : ContinuousOn f s) :
    ContinuousOn (act (I:=I) f) (tube I s) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  have e : Continuous (fun p : tube I s × I => p.1.val p.2) := by fun_prop
  refine (hf.comp_continuous e (fun p => p.1.property (mem_univ p.2))).congr ?_
  intro p
  exact (act_apply hf p.1.property p.2).symm

def lin : C(I, E →L[ℝ] F) →ₗ[ℝ] C(I,E) →ₗ[ℝ] C(I,F) :=
    { toFun := fun A =>
        { toFun := fun x => ⟨fun t => A t (x t), A.continuous.clm_apply x.continuous⟩
          map_add' := by intro f g; ext t; simp
          map_smul' := by intro a f; ext t; simp }
      map_add' := by intro a b; ext f t; rfl
      map_smul' := by intro a b; ext f t; rfl }

def appOne (A : C(I,E →L[ℝ] F)) : C(I,E) →L[ℝ] C(I,F) :=
  (lin A).mkContinuous ‖A‖ (by
    intro x
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact ((A t).le_opNorm (x t)).trans (mul_le_mul (A.norm_coe_le_norm t)
        (x.norm_coe_le_norm t) (norm_nonneg (x t)) (norm_nonneg A)))

def appLin : C(I, E →L[ℝ] F) →ₗ[ℝ] C(I,E) →L[ℝ] C(I,F) :=
    { toFun := appOne
      map_add' := by intro a b; ext f t; rfl
      map_smul' := by intro a b; ext f t; rfl }

def app : C(I, E →L[ℝ] F) →L[ℝ] C(I,E) →L[ℝ] C(I,F) := by
  let l := appLin (I:=I) (E:=E) (F:=F)
  have hb : ∀ A, ‖l A‖ ≤ 1 * ‖A‖ := by
      intro A
      rw [one_mul]
      apply ContinuousLinearMap.opNorm_le_bound (appOne A) (norm_nonneg A)
      intro x
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      exact ((A t).le_opNorm (x t)).trans (mul_le_mul (A.norm_coe_le_norm t)
        (x.norm_coe_le_norm t) (norm_nonneg (x t)) (norm_nonneg A))
  exact LinearMap.mkContinuous (σ:=RingHom.id ℝ) (E:=C(I,E →L[ℝ] F))
    (F:=C(I,E) →L[ℝ] C(I,F)) l 1 hb

@[simp] lemma app_at (A : C(I, E →L[ℝ] F)) (x : C(I,E)) (t : I) :
    app A x t = A t (x t) := rfl

def const (I : Type) [TopologicalSpace I] [CompactSpace I] : E →L[ℝ] C(I,E) :=
  LinearMap.mkContinuous (show E →ₗ[ℝ] C(I,E) from
    { toFun := ContinuousMap.const I
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }) 1 (by
    intro z
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr fun _ => le_rfl)

@[simp] lemma const_at (z : E) (t : I) : const I z t = z := rfl

end
end CoulombR3.Section3.Orbit
