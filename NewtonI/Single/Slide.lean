import NewtonI.Single.Hit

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


variable {u₁ : R3}

lemma move_X (P : Trial A) (i j : Fin A.n) (hs : s ∈ P.P.J) (ht : t ∈ P.P.J) :
    P.P.y i j t-P.P.y i j s = ∫ r in s..t, P.P.v i j r := by
  have a := uIcc_subset_Icc hs ht
  refine (Linear.segment_ftc (x:=P.P.y i j) ?_ ((P.P.cv i j).mono a)).symm
  intro r hr
  exact ((P.P.regular.dx (a hr) i).sub (P.P.regular.dx (a hr) j)).hasDerivWithinAt

lemma speed_short (m : Rates P bg) (i j : Fin A.n) (hs : s ∈ P.P.J) (ht : t ∈ P.P.J) :
    ‖P.P.y i j t-P.P.y i j s‖ ≤ P.N^(2*fee)*|t-s| := by
  rw [move_X P i j hs ht]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
    let e := uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr)
    (norm_minus m.big (m.speed i e) (m.speed j e)).bound (by norm_num [fee])

lemma three_distance (x y z : R3) :
    ‖x-y‖ ≤ ‖z-x‖+‖z-y‖ := (norm_sub_le_norm_sub_add_norm_sub _ z _).trans_eq
  (congrArg (·+‖z-y‖) (norm_sub_rev ..))

lemma radius_at (m : Rates P bg) (f : Hit P i₁ i s) (g : Hit P i₁ i₀ t)
    (near : |t-s| ≤ spanN P.N) :
    Bill P.N ‖P.P.X i s - P.P.X i₀ s‖ (-(198:ℝ)/10000) := by
  rw [span_eq P.nn] at near
  have d := speed_short m i₁ i₀ f.1 g.1
  have p := mono m.big (-(1/5:ℝ))
  have u := (mono m.big (2*fee)).mul ((mono m.big (-(1:ℝ)/50)).cut (abs_nonneg _) near)
  have v := (p.add m.big (p.add m.big u)).up (by norm_num [fee] : _ ≤ -(198:ℝ)/10000)
  refine v.cut (norm_nonneg _) ((three_distance _ _ (P.P.X i₁ s)).trans (add_le_add f.2.1 ?_))
  exact (norm_le_norm_sub_add (P.P.y i₁ i₀ s) (P.P.y i₁ i₀ t)).trans (by
    rw [norm_sub_rev,add_comm]
    exact add_le_add g.2.1 d)

lemma pair_rate (m : Rates P bg) (h : PinAt P e a) (side : Sides e i i₀)
    (f : Hit P i₁ i s) (g : Hit P i₁ i₀ t)
    (near : |t-s| ≤ spanN P.N) (dist : delta P.N ≤ |s-a|) :
    Bill P.N (P.G.Q e) (-(96:ℝ)/10000) := by
  have k := radius_at m f g near
  rw [side.radius P s] at k
  have d : P.G.Q e * delta P.N ≤ P.N^(24*fee) * ‖P.P.y e.l e.r s‖ := by
    rcases h with b|⟨_,b,_,u⟩
    · exact m.tiny_lower b f.1
    exact m.depth_lower b u f.1 dist
  refine ⟨(P.G.QQ _).le,(mul_le_mul_iff_left₀
    (show 0 < delta P.N from Real.rpow_pos_of_pos P.nn _)).mp ?_,P.one⟩
  rw [delta,←Real.rpow_add P.nn]
  exact d.trans (((mono m.big (24*fee)).mul k).bound (by norm_num [fee]))

lemma Hit.tight (m : Rates P bg) (h : Hit P i i₀ t) (h₀ : floorU P.N ≤ ‖u₁‖)
    (c : Bill P.N ‖P.P.v i i₀ t - u₁‖ (-(9:ℝ)/1000)) :
    ‖P.P.X i t-P.P.X i₀ t‖ ≤ pinR P.N := by
  have k : 2 * ‖P.P.v i i₀ t - u₁‖ ≤ floorU P.N :=
    ((scalar m.big (a:=2) (by norm_num) (by norm_num)).mul c).bound (by norm_num [fee])
  have e : floorU P.N ≤ 2*‖P.P.V i t-P.P.V i₀ t‖ := by
    have p := norm_le_norm_sub_add u₁ (P.P.v i i₀ t)
    rw [norm_sub_rev] at p
    change _ ≤ 2*‖P.P.v i i₀ t‖
    linarith only [p,k,h₀]
  apply (mul_le_mul_iff_left₀ (show 0 < floorU P.N from Real.rpow_pos_of_pos P.nn _)).mp
  apply (mul_le_mul_of_nonneg_left e (norm_nonneg _)).trans
  rw [mul_left_comm,pinR,floorU,←Real.rpow_add P.nn]
  exact (mul_le_mul_of_nonneg_left h.2.2 (by norm_num : (0:ℝ)≤2)).trans
    (((scalar m.big (a:=2) (by norm_num) (by norm_num)).mul
      (mono m.big (-(49:ℝ)/100))).bound (by norm_num [fee]))

end
end NewtonI.Coarse.Single

