import NewtonI.Coarse.Light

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

open Rough
abbrev taper (N : ℝ) := N^(-(3:ℝ)/20)

lemma slip_pos (P : Trial A) : 0 < slip P.N := Real.rpow_pos_of_pos P.nn _

lemma taper_pos (P : Trial A) : 0 < taper P.N := Real.rpow_pos_of_pos P.nn _

lemma pin_le (P : Trial A) (bg : Physical.Background) (k : ℕ) :
    Restore.pinSize bg k P.N ≤ allowance bg A.n :=
  Real.rpow_le_rpow_of_exponent_le P.one ((pinLevels_le_nuPin bg _).trans (nuPin_le_nu bg))

lemma charge (P : Trial A) (bg : Physical.Background)
    (l : A.b^100 ≤ allowance bg A.n) (k : Real.log P.N ≤ allowance bg A.n) :
    Prefix.charge P.N A.b (threshold P.N) ≤ (allowance bg A.n)^2 * taper P.N := by
  have z : 0 ≤ allowance bg A.n := (Real.rpow_pos_of_pos P.nn _).le
  have r : Real.sqrt (Real.log P.N) ≤ allowance bg A.n :=
    (Real.sqrt_le_sqrt k).trans (Real.sqrt_le_iff.mpr ⟨z,le_self_pow₀
      (Real.one_le_rpow P.one (nu_pos bg).le) (by decide)⟩)
  unfold Prefix.charge
  rw [mul_div_assoc,Real.sqrt_mul (Real.log_nonneg P.one),←mul_assoc,sq]
  have e : Real.sqrt (threshold P.N / P.N) = taper P.N := by
    rw [threshold,Real.sqrt_eq_rpow,←Real.rpow_sub_one P.nn.ne',←Real.rpow_mul P.nn.le]
    unfold taper;congr 1; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul l r (Real.sqrt_nonneg _) z) (taper_pos P).le

structure RowPrice (P : Trial A) : Prop where
  cap : P.F ≤ threshold P.N
  loss : Prefix.loss A.n A.b P.M P.q.K (threshold P.N) ≤ slip P.N

lemma row_price (h : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Physical.Matches bg A A.n) (w : P.q = qChoice bg err h₀)
    (g : Large P.N (allowance bg A.n)) : RowPrice P := by
  have u := h.room 0 (Nat.zero_le _) m P w
  have d := pin_le P bg 0
  have r := charge P bg (u.price.trans d) (u.log.trans d)
  have k : (P.q.K:ℝ)+1 ≤ allowance bg A.n := by linarith only [u.k,d,Nat.cast_nonneg (α:=ℝ) P.q.K]
  have e : P.M ≤ taper P.N := by
    refine u.reserve.trans (Real.rpow_le_rpow_of_exponent_le P.one ?_)
    have b := lam_small bg
    norm_num at b
    linarith only [Restore.bPlus_small bg,b]
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le P.one
    rw [w]
    change gamma bg err / 2 ≤ _
    linarith only [four_gamma bg h₀,eps_small bg h₀]
  calc
    _ ≤ taper P.N + allowance bg A.n * (allowance bg A.n^2*taper P.N) :=
      add_le_add e (mul_le_mul k r (Prefix.charge_nn _ _) g.xp.le)
    _ = (1+allowance bg A.n^3)*taper P.N := by ring
    _ ≤ P.N ^ ((1:ℝ)/6000)*taper P.N := by
      have z := g.unit g.xp.le le_rfl
      exact mul_le_mul_of_nonneg_right
        ((((g.fixed zero_le_one (by norm_num)).add (z.pow 3)).up (by decide : 1+1*3+1 ≤ 10000)).bound.trans
          g.power) (taper_pos P).le
    _ ≤ _ := by
      rw [taper,←Real.rpow_add P.nn]
      exact Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)

end
end NewtonI.Coarse

