import NewtonI.Tree.Speed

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

def speedOK (P : Trial A) (v : Times q) :=
  ∀ j, P.G.w (physicalEdge P q j) ≤ P.N ^ (7/10:ℝ) → v j ∉ P.speedBad (physicalEdge P q j)

lemma edge_clock (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀) (j : Ed q) :
    max (v j) 0 ∈ P.P.J := by
  have m := (a.atTime.span (TreeVolume.label q j)
    (embed_mem_edgeSet (edgeSet_mono c.within j.property))).2
  rw [pad_at] at m
  exact ⟨le_max_right _ _,max_le m P.P.origin⟩

lemma aggregate_tree (a : PrefixOK P ch C₀) (o : Orientation q) :
    ∑ j, P.penalty C₀ (physicalEdge P q j) ≤ dg bg err * Real.log P.N := by
  have inj : Injective (physicalEdge P q) := by
    intro i j hij
    apply label_injective
    rw [←key_edge P o i, ←key_edge P o j,hij]
  rw [←Finset.sum_image (f:=P.penalty C₀) inj.injOn]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun i _ _ => P.penalty_nn _ i).trans a.aggregate

def treePrice (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ)
    {n : ℕ} {H : Full n} (q : Branch H) :=
  (stepV bg h C₀ ^ 8)^Fintype.card (Ed q) * (n:ℝ)^(4*dg bg err)

lemma velcost (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (m : Matches bg A A.n) (cut : 2 ≤ C₀) (li : P.light) (ok : speedOK P v)
    (o : Orientation q) :
    ∏ j, (1 + ‖(actual o v P j).2‖)^8 ≤ treePrice bg h₀ C₀ q := by
  let F := fun j => P.penalty C₀ (physicalEdge P q j)
  have h (j) : (1 + ‖(actual o v P j).2‖)^8 ≤ stepV bg h₀ C₀^8 * Real.exp (4*F j) := by
    rw [edge_speed P o]
    have w := peak a.toPrefixOK m cut li (edge_clock c a j) (ok j)
    refine (pow_le_pow_left₀ (by positivity) w 8).trans_eq ?_
    rw [mul_pow,← Real.exp_natCast_mul]
    congr 2
    dsimp [F]
    ring
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => h j)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,←Real.exp_sum,
    ←Finset.mul_sum,treePrice,Real.rpow_def_of_pos (show 0 < (A.n:ℝ) from P.nn)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) _)
  apply Real.exp_le_exp.mpr
  have hx : ∑ j, F j ≤ dg bg err * Real.log P.N := aggregate_tree a.toPrefixOK o
  change _ ≤ Real.log P.N * _
  linarith

def rangeV (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ) (n : ℕ) :=
  (ceilingV bg h + Real.sqrt C₀) * (n:ℝ)^(dg bg err / 2)

def rangeX (bg : Background) {err : ℝ} (h : 0 < err) := bg.M + ceilingV bg h + 12

lemma rootrange (a : PrefixOK P ch C₀) (m : Matches bg A A.n)
    (cut : 2 ≤ C₀) (li : P.light) {t : ℝ} (ht : t ∈ P.P.J) (i : Fin A.n) :
    ‖P.P.X i t‖ ≤ rangeX bg h₀ ∧ ‖P.P.V i t‖ ≤ rangeV bg h₀ C₀ A.n := by
  rw [rangeX,rangeV,←cvel_eq a m,←m.2.2.2.1,add_mul]
  refine ⟨P.position a.stop li i ht,?_⟩
  have hz := Real.one_le_rpow P.one (div_nonneg (dg_pos bg h₀).le (by norm_num : (0:ℝ) ≤ 2))
  have hle := le_mul_of_one_le_right P.vel_pos.le hz
  rcases P.spike a.stop li i with hc|⟨e,_,_,hq,_,hb⟩
  · exact (hc t ht).trans (hle.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hz))))
  refine (hb t ht).2.1.trans (add_le_add hle ((angle_sqrt cut hq).trans ?_))
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hh : P.penalty C₀ e ≤ dg bg err * Real.log P.N :=
    (Finset.single_le_sum (f:=P.penalty C₀) (fun j _ => P.penalty_nn C₀ j)
      (Finset.mem_univ e)).trans a.aggregate
  rw [Real.rpow_def_of_pos (show 0 < (A.n:ℝ) from P.nn)]
  change _ ≤ Real.exp (Real.log P.N * _)
  exact Real.exp_le_exp.mpr (by linarith)

end
end NewtonI.Tree

