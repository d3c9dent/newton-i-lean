import NewtonI.Retry.Far
import NewtonI.Retry.Back
import NewtonI.Retry.Follow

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

lemma capture (env : Stage ch Mp C₀ A kit data) (h : Marks P t.turn marks)
    (pic : Picture P ch Mp C₀ C kit.Tbar t d r tm z)
    (big : 1 + max 1 (2*bg.M) ≤ (A.n:ℝ)^(1/10:ℝ))
    (hg : (288:ℝ) ≤ (A.n:ℝ)^(d2 bg/4)) (o : ordinary t.twigs t.entry (shrink t.J marks) u v)
    (eq : s(code t u,code t v) = key e) (y : P.N^(-(1/1000:ℝ)) ≤ P.G.R e) :
    Again kit data.field tm (shrink t.J marks) u v (pins t z) z.2 := by
  obtain ⟨speed,close⟩ := cap_path env h pic
  have view := env.view (Seed.scheme t) pic.seen
  obtain ⟨j,hi,_⟩ := VelocityTest.points t u o.choose
  have l : (pins t z u).1 ∈ Icc (-P.P.a.a) A.T := by
    rw [pins_at t z j.val hi,pic.seen.back,←view.time]
    exact (view.timing j.val).1
  have hk := raw_factor P h₀ env.matchA.2.1 env.matchA.2.2.1 pic.us.choice hg
  obtain ⟨s,hs,far,w⟩ := far_point pic.us.stop view.tr hk y l
  have time : s ∈ Icc (-kit.Tbar) P.P.s := by
    rw [←pic.seen.back]
    exact ⟨le_trans (neg_le_neg (show (P.G.path e).d ≤ P.P.a.a from min_le_left ..)) hs.1,hs.2⟩
  refine ⟨speed,s,⟨time.1,time.2.trans (P.P.duration.trans_eq view.time.symm)⟩,far,?_⟩
  have cast : ‖(phaseAt P (code t u) s).1 - (phaseAt P (code t v) s).1‖ ≤ TreeVolume.allowance P.N := by
    have b := cast_distance hs w
    rw [env.matchA.2.2.2.1] at b
    have m := b.trans (mul_le_mul_of_nonneg_right big (Real.rpow_pos_of_pos P.nn (-(1/5:ℝ))).le)
    have k : (A.n:ℝ)^(1/10:ℝ) * P.N^(-(1/5:ℝ)) = TreeVolume.allowance P.N := by
      rw [show (A.n:ℝ) = P.N from rfl,←Real.rpow_add P.nn]
      norm_num [TreeVolume.allowance]
    rw [here,k] at m
    rcases Sym2.eq_iff.mp eq with a|a
    · rw [a.1,a.2];exact m
    rw [a.1,a.2,norm_sub_rev];exact m
  have c := close u s time
  rw [norm_sub_rev] at c
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add c ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add cast (close v s time)))).trans ?_)
  change _ ≤ 4 * TreeVolume.allowance P.N
  linarith only [allowance_pos P.nn]


end
end NewtonI.Retry

