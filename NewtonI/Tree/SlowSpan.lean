import NewtonI.Tree.SlowRate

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
variable {M : ℝ}
open TreeVolume
variable {j₁ : Ed q}

lemma b_sq (P : Trial A) : A.b^2 ≤ P.C := by
  unfold Trial.C Settings.C
  rw [←P.scale]
  exact pow_le_pow_right₀ A.b1 (by unfold Settings.power; omega)

lemma b_le (P : Trial A) : A.b ≤ P.C :=
  (le_self_pow₀ A.b1 (by decide : (2:ℕ) ≠ 0)).trans (b_sq P)

lemma speed_scale (s : P.Stopped) (r : P.traceSize) (li : P.light) (e : Edge A.n)
    (ht : t ∈ P.P.J) : ‖P.P.v e.l e.r t‖ ≤ P.C * (P.G.path e).q t := by
  apply Pair.speed_le_q P.unit_C
  refine (norm_sub_le (P.P.V e.l t) (P.P.V e.r t)).trans ?_
  apply (add_le_add (P.speed_b s li _ ht) (P.speed_b s li _ ht)).trans
  rw [←two_mul]
  exact le_trans (le_add_of_nonneg_left zero_le_one) ((P.scale_cost r).trans (b_sq P))

lemma span_slow (s : P.Stopped) (r : P.traceSize) (li : P.light) (h : P.G.fuse P.L e)
    (ht : t ∈ P.P.J) :
    ‖P.P.y e.l e.r t‖ + ‖P.P.v e.l e.r t‖ ≤ 3*P.C^2*P.G.Q e := by
  have g := P.uniform s ((P.proposition_local s).fusion e h).1
  have hc := P.unit_C
  have hp := P.pos_C
  have hq := P.G.QQ e
  have ht₁ := Slow.dist_unit (Slow.unit P ht) (Slow.unit P (P.G.nearest e))
  have hr : (P.G.path e).r (P.G.τ e) ≤ P.C*P.G.Q e :=
    (g.minimal 0 P.P.zero).trans g.initial
  have hr' : P.G.Q e * |t - P.G.τ e| ≤ P.C*P.G.Q e :=
    (mul_le_of_le_one_right hq.le ht₁).trans (le_mul_of_one_le_left hq.le hc)
  have h₁ : ‖P.P.y e.l e.r t‖ ≤ P.C*(P.C*P.G.Q e+P.C*P.G.Q e) :=
    (g.radial t ht).trans (mul_le_mul_of_nonneg_left (add_le_add hr hr') hp.le)
  have h₂ : ‖P.P.v e.l e.r t‖ ≤ P.C*(P.C*P.G.Q e) :=
    (speed_scale s r li e ht).trans (mul_le_mul_of_nonneg_left (g.high _ ht) hp.le)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma point_span (s : P.Stopped) (r : P.traceSize) (li : P.light)
    (o : Orientation q) (i : Ed q) (h : P.G.fuse P.L (physicalEdge P q i))
    (ht : t ∈ P.P.J) :
    let z := pointAt (H:=H) P (o.child i) (o.father i) t
    ‖z.1‖ + ‖z.2‖ ≤ 3*P.C^2*P.G.Q (physicalEdge P q i) := by
  have v := span_slow s r li h ht
  rw [physical_eq P o] at v ⊢
  rcases Edge.orientation (o.ne i) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at v
    exact v
  rw [a,b] at v
  dsimp [pointAt]
  rw [norm_sub_rev,norm_sub_rev (P.P.z t (o.child i)).2]
  exact v

end
end NewtonI.Tree
