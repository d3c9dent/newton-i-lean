import NewtonI.Single.Units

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

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
variable (rel : Relates P B bg v)
def refineErr (bg : Physical.Background) (err : ℝ) :=
  min err (d2 bg / ((bg.pTube:ℝ)+1))
lemma refine_pos (bg : Physical.Background) (he : 0 < err) : 0 < refineErr bg err :=
  lt_min he (div_pos (d2_pos bg) (by positivity))

def TubeBudget (bg : Physical.Background) (err : ℝ) :=
  kappa bg err * bg.pTube ≤ d2 bg

lemma tube_budget (bg : Physical.Background) (he : 0 < err) :
    TubeBudget bg (Restore.chosenError bg (refineErr bg err)) := by
  have hc := Restore.chosen_pos bg (refine_pos bg he)
  have hj : 1 ≤ (Trial.jointPower bg.p:ℝ) := by
    have j : 0 < Trial.jointPower bg.p := by exact_mod_cast jointPower_pos bg
    exact_mod_cast j
  have kk := (le_mul_of_one_le_right (kappa_pos bg hc).le hj).trans (kappa_joint bg hc).le
  have t : Restore.chosenError bg (refineErr bg err) ≤ d2 bg / ((bg.pTube:ℝ)+1) :=
    (Restore.chosen_le bg _).trans (min_le_right ..)
  have k : kappa bg (Restore.chosenError bg (refineErr bg err)) ≤ d2 bg / ((bg.pTube:ℝ)+1) := by
    linarith only [kk,t,eps_err bg hc,hc]
  rw [le_div_iff₀ (by positivity)] at k
  unfold TubeBudget
  linarith only [k,kappa_pos bg hc]

structure Rates (P : Trial A) (bg : Physical.Background) : Prop where
  stop : P.Stopped
  size : P.traceSize
  light : P.light
  cost : Slow.charge bg A
  big : TinyScale P.N
  c : Bill P.N P.C fee
  power : Bill P.N (A.b^A.p) fee
  base : Bill P.N (A.b^Slow.basePower bg) fee
  noise : Bill P.N P.ε (-1/2+fee)

include r₁ in
lemma get_rates (m : TinyScale P.N) (tube : TubeBudget bg err) : Rates P bg := by
  have a : Bill P.N (allowance bg A.n) fee :=
    (mono m (nu bg)).up (by unfold fee;linarith only [nu_cost bg])
  refine ⟨r₁.ready.stop,r₁.tr,r₁.light,r₁.room.charge,m,a.cut P.pos_C.le r₁.cost_le,
    ?_,a.cut (pow_nonneg A.bp.le _) (r₁.room.base.trans (pin_le P bg _)),?_⟩
  · refine a.cut (pow_nonneg A.bp.le _) ?_
    rw [P.scale,r₁.ready.choice,matches_tube r₁.matchA]
    change (P.N ^ kappa bg err)^bg.pTube ≤ P.N ^ nu bg
    rw [←Real.rpow_mul_natCast P.nn.le]
    have h := d2_le_chi_div_200 bg
    unfold chiMin at h
    exact Real.rpow_le_rpow_of_exponent_le P.one
      (tube.trans (by linarith only [h,nu_pos bg]))
  rw [Trial.ε,r₁.ready.choice]
  change Bill P.N (P.N ^ (-(1/2:ℝ)+lamStar bg)) _
  apply (mono m _).up
  have h := lam_small bg
  norm_num at h
  unfold lamStar fee
  linarith

end
end NewtonI.Coarse.Single
