import NewtonI.Retry.Path

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed
open NewtonI.Speed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

lemma initial_speed (P : Trial A) (e : Edge A.n) :
    ‖P.P.v e.l e.r 0‖ ≤ max 1 (2*A.M)*(P.G.path e).Q := by
  change _ ≤ _*min 1 (‖P.P.y e.l e.r 0‖ + ‖P.P.v e.l e.r 0‖ +
    Real.sqrt ((P.N*‖P.P.y e.l e.r 0‖)⁻¹))
  rw [mul_min_of_nonneg _ _ (zero_le_one.trans (le_max_left ..)),mul_one]
  exact le_min (P.initial_rel_speed.trans (le_max_right ..))
    ((le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left ..))))

lemma cast_distance (y : s ∈ edgeSupport P e)
    (b : ‖P.P.y e.l e.r (max s 0)‖ ≤ here P.N) :
    ‖(phaseAt P e.l s).1 - (phaseAt P e.r s).1‖ ≤
      (1 + max 1 (2*A.M))*here P.N := by
  unfold phaseAt Restoration.castPin
  simp only
  rw [add_sub_add_comm,←smul_sub,add_mul,one_mul]
  refine (norm_add_le ..).trans (add_le_add b ?_)
  rw [norm_smul,Real.norm_eq_abs]
  by_cases h : 0 ≤ s
  · rw [min_eq_right h,abs_zero,zero_mul]
    exact mul_nonneg (zero_le_one.trans (le_max_left ..)) (Real.rpow_pos_of_pos P.nn _).le
  rw [max_eq_right (le_of_not_ge h),min_eq_left (le_of_not_ge h),abs_of_neg (lt_of_not_ge h)]
  rw [max_eq_right (le_of_not_ge h)] at b
  have d : -s ≤ (P.G.path e).r 0 / (P.G.path e).Q :=
    (neg_le.mp y.1).trans (min_le_right ..)
  refine (mul_le_mul_of_nonneg_left (initial_speed P e) (neg_nonneg.mpr (le_of_not_ge h))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (((le_div_iff₀ (P.G.path e).QQ).mp d).trans b)
    (zero_le_one.trans (le_max_left ..))


end
end NewtonI.Retry
