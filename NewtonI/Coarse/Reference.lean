import NewtonI.Coarse.Growth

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
variable {X N R c b T : ℝ} {j₀ : ℕ}

lemma log_cost (h : 1 ≤ a) (k : Cost X j₀ a) : Cost X j₀ |Real.log a| := by
  rw [abs_of_nonneg (Real.log_nonneg h)]
  exact ⟨Real.log_nonneg h,(Real.log_le_self (zero_le_one.trans h)).trans k.bound,k.big⟩

structure LocalFee (N X a T b : ℝ) : Prop where
  large : Large N X
  unit : unitBallVolumeR3 ≤ X
  log : Real.log N ≤ X
  two : (Real.log 2)⁻¹ ≤ X
  left : 0 < a
  right : 0 < T
  charge : 0 < b
  cost₁ : a⁻¹ ≤ X
  cost₂ : T⁻¹ ≤ X
  cost₃ : b⁻¹ ≤ X

lemma logWeight (s : LocalFee N X a T b)
    (r : Cost X 5 R) (h : 1 ≤ R) (d : Cost X 1 c⁻¹) (u : 1 ≤ c⁻¹) :
    Cost X 50 (FreePin.Z c R) := by
  have rr := s.large
  have p := rr.fixed (a:=1) zero_le_one (by norm_num)
  have t := rr.fixed (a:=2) (by norm_num) (by norm_num)
  have g := rr.fixed (a:=8) (by norm_num) (by norm_num)
  have v := rr.unit unitBallVolumeR3_nonneg s.unit
  have w := rr.unit (inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))) s.two
  have e := ((p.add r).mul r).mul d
  have o : 1 ≤ (1+R)*R*c⁻¹ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h) u
  have k := log_cost o e
  unfold FreePin.Z FreePin.K FreePin.B
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact (v.add ((g.mul v).mul (t.add ((k.add p).mul w)))).up (by decide)

lemma ref_cost (s : LocalFee N X a T b)
    (r : Cost X 5 R) (h : 1 ≤ R) (d : Cost X 1 c⁻¹) (u : 1 ≤ c⁻¹) :
    Cost X 250 (FreePin.Cden c R a T b) := by
  have rr := s.large
  have p := rr.fixed (a:=1) zero_le_one (by norm_num)
  have t := rr.fixed (a:=2) (by norm_num) (by norm_num)
  have x := rr.unit (inv_nonneg.mpr s.left.le) s.cost₁
  have y := rr.unit (inv_nonneg.mpr s.right.le) s.cost₂
  have z := rr.unit (inv_nonneg.mpr s.charge.le) s.cost₃
  have m := log_cost u d
  rw [Real.log_inv,abs_neg] at m
  have g := ((r.pow 2).mul (t.mul y)).add (r.mul ((t.add m).pow 2))
  have l := (r.mul ((p.add r).pow 3)).mul (p.add (r.mul x))
  have j := logWeight s r h d u
  unfold FreePin.Cden FreePin.P FreePin.G
  simp only [div_eq_mul_inv]
  exact (((t.mul (g.add l)).mul j).mul z).up (by decide)

lemma tariff_bound {F : PriceData} {M : ℝ}
    (s : LocalFee F.N X F.a F.T F.A₀) (f : F.Sound)
    (r : Cost X 1 F.R) (u : Cost X 1 F.b) (z : Cost X 1 (F.N^F.δ))
    (k : Cost X 2 M) :
    Cost X 300 (roughCost F M) ∧ Cost X 5 (ceilingR F) := by
  have p := s.large.fixed (a:=1) zero_le_one (by norm_num)
  have j := (r.add (u.pow 2)).up (by decide : 1+1*2+1 ≤ 5)
  have e : 1 ≤ F.N^F.δ := Real.one_le_rpow s.large.ge f.df
  have d : (floorCoeff F)⁻¹ = F.N^F.δ := inv_inv _
  have g := ref_cost s j (ceilingR_one f) (c:=floorCoeff F) (by rw [d]; exact z) (by rwa [d])
  have l := s.large.unit (Real.log_nonneg s.large.ge) s.log
  exact ⟨(((p.add u).mul (p.add k)).mul (g.mul (l.pow 3))).up (by decide), j⟩

end
end NewtonI.Coarse
