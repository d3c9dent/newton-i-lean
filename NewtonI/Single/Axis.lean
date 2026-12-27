import NewtonI.Single.Duration
import NewtonI.Single.Encounter

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 510000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 480
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {u₁ : R3} {τ : ℝ}
namespace Encounter
variable (enc : Encounter P bg e i i₀ i₁ s a t u₁)
include enc
lemma wait : P.G.Q e ≤ P.N^((11:ℝ)/1000)*|t-s| := by
  apply duration enc.rate.big (A.scale.ge.trans (q_lower P e)) (abs_nonneg _)
  have r : P.G.Q e * delta P.N ≤ P.N^(24*fee) * ‖P.P.y e.l e.r s‖ := by
    rcases enc.pin with b|⟨_,b,_,u⟩
    · exact enc.rate.tiny_lower b enc.f.1
    exact enc.rate.depth_lower b u enc.f.1 enc.away
  rw [←enc.sides.radius P s] at r
  apply r.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg P.nn.le _)
  have g := speed_short enc.rate i₁ i₀ enc.f.1 enc.g.1
  have e₁ := norm_le_norm_sub_add (P.P.y i₁ i₀ s) (P.P.y i₁ i₀ t)
  rw [norm_sub_rev] at e₁
  have h : ‖P.P.y i₁ i₀ s‖ ≤ P.N^(2*fee)*|t-s| + pinR P.N :=
    e₁.trans (add_le_add g enc.end_pin)
  exact (three_distance _ _ _).trans ((add_le_add enc.start_pin h).trans_eq (by ring))

lemma axial {Y : R3} (a₀ : ‖P.P.y i i₀ s-Y‖ ≤ P.G.Q e*ratio P.N) :
    ∃ c : ℝ, ‖u₁-c • Y‖ ≤ thin P.N := by
  have h : 0 < |t-s| := pos_of_mul_pos_right ((P.G.QQ _).trans_le enc.wait)
    (Real.rpow_nonneg P.nn.le _)
  have ht := abs_pos.mp h
  refine ⟨-(t-s)⁻¹,(mul_le_mul_iff_right₀ h).mp ?_⟩
  rw [←Real.norm_eq_abs,←norm_smul,Real.norm_eq_abs,mul_comm |t-s|,smul_sub,smul_smul,
    mul_neg,mul_inv_cancel₀ ht,neg_one_smul,sub_neg_eq_add]
  have q := (norm_sub_le _ _).trans (add_le_add enc.tube a₀)
  rw [show P.P.X i s-P.P.X i₀ s+(t-s) • u₁-(P.P.y i i₀ s-Y) = (t-s) • u₁+Y by
    change _ - (P.P.X i s-P.P.X i₀ s-Y) = _; abel] at q
  exact q.trans (budget enc.rate.big (A.scale.ge.trans (q_lower P e)) h.le enc.wait)

end Encounter

end
end NewtonI.Coarse.Single
