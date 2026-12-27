import NewtonI.Single.History
import NewtonI.Single.Band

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


def Sides (e : Edge A.n) (i j : Fin A.n) := (e.l = i ∧ e.r = j) ∨ (e.l = j ∧ e.r = i)

lemma Sides.radius (P : Trial A) (t : ℝ) (f : Sides e i i₀) :
    ‖P.P.X i t-P.P.X i₀ t‖ = ‖P.P.y e.l e.r t‖ := by
  change _ = ‖P.P.X e.l t-P.P.X e.r t‖
  rcases f with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  exact norm_sub_rev ..

lemma norm_minus {N a b : ℝ} {x y : R3}
    (m : TinyScale N) (p : Bill N ‖x‖ a) (q : Bill N ‖y‖ b) :
    Bill N ‖x-y‖ (max a b+fee) :=
  (p.add m q).cut (norm_nonneg _) (norm_sub_le _ _)

lemma span_eq {N : ℝ} (h : 0 < N) : spanN N = N ^ (-(1:ℝ)/50) := by
  rw [spanN,roughDelta,←Real.rpow_mul_natCast h.le]
  congr 1;norm_num

namespace Rates
variable (m : Rates P bg)
include m

lemma speed (i : Fin A.n) (ht : t ∈ P.P.J) :
    Bill P.N ‖P.P.V i t‖ fee := by
  have z := (P.scale_cost m.size).trans (b_sq P)
  exact m.c.cut (norm_nonneg _) ((P.speed_b m.stop m.light i ht).trans
    (by linarith only [z,P.high]))

lemma field (i : Fin A.n) (_hs : s ∈ P.P.J) (_ht : t ∈ P.P.J)
    (gap : |t-s| ≤ spanN P.N) :
    Bill P.N ‖∫ u in s..t, P.P.E i u‖ (fee+ -(1:ℝ)/50) := by
  have z := P.vel_b m.size
  rw [←P.vel_cost] at z
  unfold core at z
  have r := m.bk.cut A.D.B.hEmax (by
    linarith only [z,A.mass,tidal_nn A,Nat.cast_nonneg (α:=ℝ) P.q.K])
  rw [span_eq P.nn] at gap
  exact (r.mul (mono m.big (-(1:ℝ)/50))).cut (norm_nonneg _)
    ((intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u _ => A.D.B.hE_bound_global u (P.P.X i u))).trans
        (mul_le_mul_of_nonneg_left gap A.D.B.hEmax))

lemma increment (i : Fin A.n) (hs : s ∈ P.P.J) (ht : t ∈ P.P.J)
    (gap : |t-s| ≤ spanN P.N)
    (price : ∀ u ∈ P.P.J, Bill P.N ‖Restore.dev P i u‖ (-(94:ℝ)/10000)) :
    Bill P.N ‖P.P.V i t-P.P.V i s‖ (-(93:ℝ)/10000) := by
  have e := norm_minus m.big (price _ ht) (price _ hs)
  have z := m.field i hs ht gap
  have d := e.norm_add m.big le_rfl z
  rw [Restore.dev_inc P i hs ht,sub_add_cancel] at d
  exact d.up (by norm_num [fee])

lemma lone (i : Fin A.n) (price : RowPrice P) (a : ∀ j, i ≠ j → ¬Hard P i j)
    (ht : t ∈ P.P.J) : Bill P.N ‖Restore.dev P i t‖ (-(94:ℝ)/10000) := by
  have h := (zero_source m.stop price (show (0:ℝ)≤0 from le_rfl) a).error _ ht
  simp only [discrepancy,Pi.zero_apply,intervalIntegral.integral_zero,sub_zero] at h
  exact (((scalar m.big (a:=2) (by norm_num) (by norm_num)).mul
    (mono m.big (-(1:ℝ)/8))).cut (norm_nonneg _) h).up (by norm_num [fee])

lemma member (h : Specified P e) (side : Sides e i i₀)
    (low : Bill P.N (P.G.Q e) (-(96:ℝ)/10000)) (ht : t ∈ P.P.J) :
    Bill P.N ‖Restore.dev P i t‖ (-(94:ℝ)/10000) := by
  have cost : P.P.I e.l e.r ≤ A.b^100*P.G.Q e := by
    rcases h with h|h
    · exact (P.tracked m.stop h).2.1.trans (by
        rw [mul_comm]
        exact mul_le_mul (pow_le_pow_right₀ A.b1 (by decide)) (q_lower P e) A.D.hs.le (pow_nonneg A.bp.le _))
    exact m.stop.incident e h.1.1.2
  have imp := ((m.bk.pow 100).mul low).cut (show 0 ≤ P.P.I e.l e.r from
    (norm_nonneg _).trans (P.P.push_bound e.ne ht)) cost
  have r : ‖P.P.prim i i₀ t‖ ≤ P.ε ∧ ‖P.P.push i i₀ t‖ ≤ P.P.I e.l e.r := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(m.errors h t ht).1,P.P.push_bound e.ne ht⟩
    exact ⟨(m.errors h t ht).2,(P.P.push_bound e.ne.symm ht).trans_eq (P.P.I_symm ..)⟩
  have a := (m.noise.cut (norm_nonneg _) r.1).norm_add m.big le_rfl (imp.cut (norm_nonneg _) r.2)
  rw [Restore.prim P _ _ ht,sub_add_cancel] at a
  exact a.up (by norm_num [fee])
end Rates

end
end NewtonI.Coarse.Single

