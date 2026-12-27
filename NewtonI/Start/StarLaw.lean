import NewtonI.Start.Pattern
import NewtonI.Descent.Phase

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

/-- Add the cost of a single tiny pair inside every tree kernel. Positivity
allows the same product to pay for any location of that pair. -/
def surplus (R t : ℝ) := (Descent.box R).indicator (fun _ => t)
def withStar (F : NewtonBackground) (N A R t : ℝ) (z : Pt) :=
  boosted F N A z + surplus R t z

lemma surplus_m (R t : ℝ) : Measurable (surplus R t) :=
  measurable_const.indicator (Descent.box_meas _)

lemma surplus_n (R t : ℝ) (z : Pt) : surplus R t (-z) = surplus R t z := by
  simp [surplus,Set.indicator,Descent.box,Metric.mem_closedBall,dist_zero_right]

lemma surplus_nn (R : ℝ) (ht : 0 ≤ t) (z : Pt) : 0 ≤ surplus R t z :=
  indicator_nonneg (fun _ _ => ht) _

lemma withStar_neg (F : NewtonBackground) (N A R t : ℝ) (z : Pt) :
    withStar F N A R t (-z) = withStar F N A R t z := by
  rw [withStar,withStar,surplus_n,boosted_neg]

lemma withStar_nn (F : NewtonBackground) (hn : 1 ≤ N) (ha : 0 < A) (ht : 0 ≤ t) (z : Pt) :
    0 ≤ withStar F N A R t z :=
  add_nonneg (boosted_nn hn ha F z) (surplus_nn _ ht _)

def allowance (F : NewtonBackground) (R t : ℝ) := F.Cf * (t * (Pair.ballC*R^3)^2)

lemma surplus_law (F : NewtonBackground) (hR : 0 ≤ R) (ht : 0 ≤ t) (x : Pt) :
    (∫⁻ y, ENNReal.ofReal (surplus R t (x-y)) ∂law F) ≤ ENNReal.ofReal (allowance F R t) := by
  refine (with_law F x _ (surplus_m R t).ennreal_ofReal).trans ?_
  have eq : (fun z => ENNReal.ofReal (surplus R t z)) =
      (Descent.box R).indicator (fun _ => ENNReal.ofReal t) := by
    ext z
    simp [surplus,Set.indicator,apply_ite ENNReal.ofReal]
  rw [eq,lintegral_indicator (Descent.box_meas _),setLIntegral_const,Descent.box_volume hR,
    ← ENNReal.ofReal_mul ht,← ENNReal.ofReal_mul F.hCf.le]
  exact le_rfl

def starKernel (F : NewtonBackground) (hn : 1 < N) (hl : 1 ≤ Real.log N) (ha : 0 < A)
    (hR : 0 ≤ R) (ht : 0 ≤ t) : Kernel F where
  f z := ENNReal.ofReal (withStar F N A R t z)
  even z := by rw [withStar_neg]
  meas := ((boosted_meas F N A).add (surplus_m R t)).ennreal_ofReal
  price := ENNReal.ofReal (boostFee F A / (N*Real.log N)) + ENNReal.ofReal (allowance F R t)
  one x := by
    refine (lintegral_mono (g := fun y => ENNReal.ofReal (boosted F N A (x-y)) +
        ENNReal.ofReal (surplus R t (x-y))) (fun _ => ENNReal.ofReal_add_le ..)).trans ?_
    have mx : Measurable fun y => ENNReal.ofReal (boosted F N A (x-y)) :=
      ((boosted_meas F N A).comp (measurable_const.sub measurable_id)).ennreal_ofReal
    rw [lintegral_add_left mx]
    exact add_le_add (boosted_law F hn hl ha x) (surplus_law F hR ht x)

end
end NewtonI.Start

