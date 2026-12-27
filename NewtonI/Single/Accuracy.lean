import NewtonI.Single.Geometry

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


abbrev nearSize (N : ℝ) := N^(-(1:ℝ)/12)
abbrev residualSize (N : ℝ) := N^(-(1:ℝ)/7)
abbrev ratio (N : ℝ) := N^(-(1:ℝ)/16)

namespace Rates
variable (m : Rates P bg)
include m

lemma prim (h : Specified P e) :
    P.P.Controlled e.l e.r (A.S*residualSize P.N) := by
  have r : P.ε ≤ A.S*residualSize P.N := by
    rw [Cover.Family.S,A.scale,Pair.scale]
    change P.ε ≤ P.N ^ (-(1:ℝ)/3) * residualSize P.N
    rw [residualSize,←Real.rpow_add P.nn]
    exact m.noise.bound (by norm_num [fee])
  exact fun u hu => ⟨((m.errors h u hu).1.trans r),((m.errors h u hu).2.trans r)⟩

lemma gap : nearSize P.N + A.b^A.p*(A.S*residualSize P.N/A.S) +
    2*(A.S*residualSize P.N)/A.S ≤ A.δ := by
  rw [mul_div_cancel_left₀ _ A.D.hs.ne',mul_div_assoc,mul_div_cancel_left₀ _ A.D.hs.ne',
    Cover.Family.δ,Tube.thickness,←one_div,le_div_iff₀ (pow_pos A.bp _),
    Nat.mul_comm 5,pow_mul]
  have a := mono m.big (-(1:ℝ)/7)
  have b := scalar m.big (a:=2) (by norm_num) (by norm_num)
  exact ((((mono m.big (-(1:ℝ)/12)).add m.big (m.power.mul a)).add m.big
    (b.mul a)).mul (m.power.pow 5)).unit (by norm_num [fee])

lemma oscillation (n : Rates Q bg) (a : Specified P e) (b : Specified Q e)
    (ht : t ∈ P.commonSet Q) (hs : s ∈ P.commonSet Q) :
    ‖Slow.err P Q e s t‖ ≤ 8*(A.S*residualSize P.N) := by
  have c (t) (ht : t ∈ P.commonSet Q) : ‖Slow.residual P Q e t‖ ≤ 4*(A.S*residualSize P.N) := by
    obtain ⟨a₁,b₁⟩ := m.prim a _ (P.common_left Q ht)
    obtain ⟨a₂,b₂⟩ := n.prim b _ (P.common_right Q ht)
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add a₁ b₁))
      ((norm_sub_le _ _).trans (add_le_add a₂ b₂))).trans_eq (by change _ + (A.S*residualSize P.N+A.S*residualSize P.N) = _; ring))
  exact (norm_sub_le _ _).trans ((add_le_add (c t ht) (c s hs)).trans_eq (by ring))

lemma compress {Z W L : ℝ}
    (b : Bill P.N Z fee) (c : Bill P.N W (6*fee))
    (l : A.S ≤ L) :
    Z * (8*(A.S*residualSize P.N) + W*L*nearSize P.N) ≤ L*ratio P.N := by
  have a := scalar m.big (a:=8) (by norm_num) (by norm_num)
  have d := (b.mul ((a.mul (mono m.big (-(1:ℝ)/7))).add m.big
    (c.mul (mono m.big (-(1:ℝ)/12))))).bound (by norm_num [fee] : _ ≤ -(1:ℝ)/16)
  have r := Real.rpow_nonneg P.nn.le (-(1:ℝ)/7)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d (A.D.hs.le.trans l))
  have h : 8*(A.S*residualSize P.N) ≤ 8*(L*residualSize P.N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l r) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) b.nn).trans_eq (by unfold nearSize residualSize; ring)

end Rates

end
end NewtonI.Coarse.Single

