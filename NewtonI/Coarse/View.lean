import NewtonI.Coarse.Free

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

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

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}

structure View (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (B : Kit) (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) (q : Branch H)
    (x : H.verts) (d : ℝ) (o : Orientation q) (v : Times q) (t₀ : H.verts → ℝ)
    (use : Set (Ed q)) (z₂ : Phases (Ed q) × PhasePoint) : Prop where
  scheme : Scheme bg h₀ p q x d
  setup : Calibrated ch Mp C₀ B.Tbar A.n
  matchA : Physical.Matches bg A A.n
  ready : Ready P ch Mp C₀ p l (pad q v) t₀
  back : P.P.a.a = B.Tbar
  time : B.T = A.T
  eq : MatchesPins o x use v (lay p l q v t₀) (rad H d) P z₂

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
include r₁

lemma ht : B.T ≤ 1 := by
  rw [r₁.time,r₁.matchA.2.1]
  linarith only [bg.hTshort]
lemma tr : P.traceSize := (r₁.ready.word r₁.ready.toPrefixOK r₁.setup.toTuned r₁.matchA).tl
lemma light : P.light := observe_light r₁.setup.speed r₁.ready.toPrefixOK
lemma room : Restore.Room P bg 0 (trackCost bg Mp ch.B) ch.c :=
  r₁.setup.room 0 (Nat.zero_le _) r₁.matchA P r₁.ready.choice

lemma timing (j : Ed q) : v j ∈ B.interval ∧ max (v j) 0 ∈ P.P.J := by
  have h := edge_horizon r₁.scheme.toFrame r₁.ready j
  exact ⟨⟨(neg_le_neg ((min_le_left _ _).trans r₁.back.le)).trans h.1,
    h.2.trans (P.P.duration.trans_eq r₁.time.symm)⟩,edge_clock r₁.scheme.toFrame r₁.ready _⟩

lemma anchor (x : H.verts) : (lay p l q v t₀).anchor x ∈ P.P.J :=
  ⟨le_max_right _ _,((r₁.ready.fits r₁.ready) x).trans (min_le_left ..)⟩

lemma small_slow :
    stretch A * slowScale P.N P.L.nu ≤ slip P.N := by
  rw [nu_eq r₁.ready.toPrefixOK]
  refine (mul_le_mul_of_nonneg_right (stretch_small r₁.ready.toPrefixOK)
    (Real.rpow_nonneg P.nn.le _)).trans ?_
  change P.N^(nu bg/1000) * P.N^(-(1/3:ℝ)+nu bg) ≤ _
  rw [← Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [nu_short bg])

lemma rad_small : rad H d ≤ slip P.N := by
  have a := lam_small bg
  norm_num at a
  exact Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith only [r₁.scheme.band.2,a])

lemma crossing (j : Ed q) : ‖z₂.1 j - actual o v P j‖ ≤ 2*slip P.N := by
  by_cases h : lost q j
  · refine (cell_near (Real.rpow_pos_of_pos P.nn _) (r₁.eq.free j h)).trans ?_
    exact mul_le_mul_of_nonneg_left r₁.rad_small (by norm_num)
  rw [r₁.eq.kept _ (not_not.mp h)]
  by_cases f : j.val ∈ q.order.R.edgeSet
  · have fu := paired_fuse r₁.scheme.toFrame r₁.ready o f
    have g (use' : Set (Ed q)) :
        ‖pinData o use' v (lay p l q v t₀) P j‖ ≤ slip P.N := by
      have t := (in_slow_box r₁.scheme.toFrame r₁.ready r₁.tr r₁.light o j fu use').2
      rw [Prod.norm_def]
      exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans (t.trans r₁.small_slow)
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (g use) (by simpa [pinData] using g univ))
  rw [pinData,ite_eq_right (by simp [f]),sub_self,norm_zero]
  exact mul_nonneg (by norm_num) (slip_pos P).le
end View

end
end NewtonI.Coarse
