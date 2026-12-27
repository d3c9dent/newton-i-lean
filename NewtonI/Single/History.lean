import NewtonI.Single.Accuracy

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


def PinAt (P : Trial A) (e : Edge A.n) (s : ℝ) :=
  P.P.tiny e ∨ ∃ (r : P.Stopped) (h : P.deep e), P.N^(-(7:ℝ)/25) < P.G.Q e ∧
    s ∈ P.traverse r h

lemma PinAt.specified (h : PinAt P e s) : Specified P e := by
  rcases h with h|⟨_,a,b,_⟩
  · exact .inl h
  exact .inr ⟨a,b⟩

lemma precision (m : Rates P bg) (n : Rates Q bg)
    (h : PinAt P e s) (k : PinAt Q e s) (kind : P.P.tiny e ↔ Q.P.tiny e)
    (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (x₀ : Slow.x P Q e s = 0) (w₀ : Slow.w P Q e s = 0)
    (close : ∀ u ∈ P.commonSet Q, Slow.beside P Q e u (nearSize P.N)) :
    ‖Slow.x P Q e t‖ ≤ P.G.Q e * ratio P.N := by
  have a := h.specified
  have b := k.specified
  have hp := mul_nonneg A.D.hs.le (Real.rpow_nonneg P.nn.le (-(1:ℝ)/7))
  have L := q_lower P e
  rcases h with h|⟨_,d,r,pin⟩
  · apply (Slow.common_reference h (m.prim a) (n.prim b) hs ht x₀ w₀ close m.gap).trans
    have unit : Bill P.N 1 (6*fee) :=
      (scalar m.big (by norm_num) (by norm_num)).up (by norm_num [fee])
    have y := m.compress m.power unit L
    rw [one_mul] at y
    apply le_trans _ y
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right
      (by norm_num) hp) (mul_le_mul_of_nonneg_right L
        (Real.rpow_nonneg P.nn.le _))) m.power.nn
  rcases k with k|⟨_,dk,rk,pin'⟩
  · exact (d.1.2 (kind.mpr k)).elim
  let D : Slow.Feedback P Q e s t (3*P.C^2*P.G.Q e) (nearSize P.N)
      (8*(A.S*residualSize P.N)) :=
    ⟨hs,ht,x₀,w₀,fun u hu => (le_add_of_nonneg_right (norm_nonneg _)).trans
      (m.span a (P.common_left Q (uIcc_subset_Icc hs ht hu))),
      fun u hu => (close _ (uIcc_subset_Icc hs ht hu) _ (Or.inr rfl)).1,
      fun u hu => m.oscillation n a b (uIcc_subset_Icc hs ht hu) hs⟩
  refine (D.deep m.cost m.stop n.stop d dk pin pin').trans ?_
  rw [←mul_assoc A.R]
  have r₁ := m.bk.cut A.field.pos m.cost.2.2.1
  have r₂ := scalar m.big (a:=3) (by norm_num) (by norm_num)
  exact m.compress m.base ((r₁.mul (r₂.mul (m.c.pow 2))).up (by norm_num [fee])) L

end
end NewtonI.Coarse.Single
