import NewtonI.Tree.SlowSpan
import CoulombR3.Section3.VolumeSlowLaw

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

def stretch (A : Cover.Family) := 9 * (A.b^Settings.power (Physical.Prefix.profilePower A))^3

lemma stretch_eq (P : Trial A) : stretch A = 9*P.C^3 := by
  rw [stretch,P.scale]

lemma cast_le {t m : ℝ} (z : PhasePoint) (hm : 0 ≤ m) (h : -m ≤ t) :
    ‖(castPin t z).1‖ + ‖(castPin t z).2‖ ≤ (1+m)*(‖z.1‖+‖z.2‖) := by
  have a := norm_add_le z.1 (min t 0 • z.2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (min_le_right _ _)] at a
  have b : -(min t 0) ≤ m := neg_le.mp (le_min h (neg_nonpos.mpr hm))
  dsimp [castPin]
  linarith only [a,mul_le_mul_of_nonneg_right b (norm_nonneg z.2),mul_nonneg hm (norm_nonneg z.1)]

lemma pin_span (s : P.Stopped) (r : P.traceSize) (li : P.light)
    (o : Orientation q) (i : Ed q) (h : P.G.fuse P.L (physicalEdge P q i))
    (ht : v i ∈ edgeSupport P (physicalEdge P q i)) (fit : L.Fits P.P.s)
    (use : Set (Ed q)) :
    let z := pinData o use v L P i
    ‖z.1‖ + ‖z.2‖ ≤ stretch A * P.G.Q (physicalEdge P q i) := by
  rw [stretch_eq P]
  have mc : A.M ≤ P.C := P.mass_le_Cvel.trans ((P.vel_b r).trans (b_le P))
  have hc := P.unit_C
  have hp := P.pos_C
  have cost : 1 + 2*A.M ≤ 3*P.C := by linarith
  have base := P.G.QQ (physicalEdge P q i)
  dsimp only [pinData]
  split
  · refine (point_span s r li o i h (show L.anchor (o.child i) ∈ P.P.J from
      ⟨le_max_right _ _,fit _⟩)).trans ?_
    apply mul_le_mul_of_nonneg_right _ base.le
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hc (by decide))
      (sq_nonneg _) (by norm_num)
  have tm : max (v i) 0 ∈ P.P.J := ⟨le_max_right _ _,max_le ht.2 P.P.origin⟩
  have ht' := (neg_le_neg (Restore.back_window P _)).trans ht.1
  refine (cast_le (pointAt (H:=H) P (o.child i) (o.father i) (max (v i) 0))
    (by linarith only [A.mass]) ht').trans ?_
  apply (mul_le_mul cost (point_span s r li o i h tm) (by positivity) (by positivity)).trans_eq
  ring

lemma in_slow_box (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (r : P.traceSize) (li : P.light) (o : Orientation q) (i : Ed q)
    (h : P.G.fuse P.L (physicalEdge P q i)) (use : Set (Ed q)) :
    (v i,pinData o use v (lay p l q v t₀) P i) ∈
      slowBox P.P.a.a A.T P.N P.L.nu (stretch A) := by
  have ht := edge_horizon c a i
  have fit : (lay p l q v t₀).Fits P.P.s := by
    intro y
    exact ((a.fits a) y).trans (min_le_left _ _)
  have hp : 0 < stretch A := by rw [stretch_eq P]; have := P.pos_C; positivity
  exact ⟨⟨(neg_le_neg (min_le_left _ _)).trans ht.1,ht.2.trans P.P.duration⟩,
    (pin_span a.stop r li o i h ht fit use).trans (mul_le_mul_of_nonneg_left h hp.le)⟩

end
end NewtonI.Tree


