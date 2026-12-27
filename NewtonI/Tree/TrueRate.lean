import NewtonI.Tree.Mass

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}
open Weights

variable {F : PriceData} {D : ℝ → ℝ} {a : ℝ} {j₀ : RoughPin}
open PriceData
variable {u₁ : R3} {r₀ : ℝ}
variable {j : RoughPin} {J : Set ℝ} {z₂ : PhasePoint} {k : ℕ}
open MeasureTheory

def toll (j : RoughPin) := ENNReal.ofReal ((1+‖j.2.2‖)^8)

lemma active_pay (a : PrefixOK P ch C₀) (r : P.traceSize)
    (ht : t ≤ P.P.s) {u : R3} (hu : ‖u‖ = ‖P.P.v e.l e.r (max t 0)‖) :
    (P.G.extra e).Λ ≤ (priceData A bg ch P.P.a.a).lift ‖u‖ := by
  have z := (P.G.path e).mult_bounds A.b P.q.c P.q.D
  change (P.G.extra e).Λ ≤ 1 + if ‖u‖ ≤ P.N^(-(qChoice bg err h₀).c/2) then P.N^(qChoice bg err h₀).D else 0
  by_cases b : 1 < (P.G.extra e).Λ
  · have h := P.active_velocity a.stop r b ht
    have d : (P.G.extra e).Λ ≤ 1+P.N^P.q.D := z.2
    rw [a.choice] at h d
    rw [ite_eq_left (hu.le.trans h)]
    exact d
  apply (not_lt.mp b).trans
  apply le_add_of_nonneg_right
  split <;> first | exact le_rfl | exact Real.rpow_nonneg P.nn.le _

lemma rate_neg {Y : Pulse} (E : Weights.Extra Y)
    (g : F.N = Y.N) (b : F.a = Y.a) (p : F.Z = Y.Z)
    (hh : Y.r 0 = ‖(pre j).2.1‖) (hq : Y.Q = TreeVolume.scale F.N (pre j).2)
    (w : F.inNeg j) (h : E.Λ ≤ F.lift ‖j.2.2‖) (D : ℝ → ℝ) :
    ENNReal.ofReal (E.ω.init / Y.d) ≤
      toll j * (ENNReal.ofReal F.N⁻¹ * F.ordinary D j) := by
  have r := Y.rad _ Y.zero
  have q := Y.QQ
  have hd := Y.dd
  have n := Y.nn
  have z := Y.ZZ
  have v := E.one.trans h
  have i : TreeVolume.start F.N F.a (pre j).2 =
      (Y.d*Y.r 0^2*Y.Q^2)⁻¹ := by rw [Pulse.d,hh,hq,b]; rfl
  rw [PriceData.ordinary]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right
    (mul_le_mul_right (le_add_right le_rfl) _) _) _)
  rw [PriceData.minus,indicator_of_mem (show j ∈ Set.ofPred F.inNeg from w),toll,p,i,g,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [kernelV]
  change E.Λ*(Y.start/Y.Z)/Y.d ≤ _
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (div_pos Y.initial z).le) hd.le).trans_eq ?_
  unfold Pulse.start Pulse.m
  field_simp

end
end NewtonI.Tree

