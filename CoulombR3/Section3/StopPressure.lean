import CoulombR3.Section3.StopRegular
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Stop
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}



open Section2.Particles Orbit Diagonal
variable {P : GroupSystem n} {r : Coordinates.Range} {B : ExtendedBackground}
  {A D₀ Z : ℝ} {H : Full n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
  {f : Sym2 (Fin n) → LocalEdge P} {M₀ : ℕ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat
variable {p : LocalTestParams} {y : State n}

def StrictTop (r : Coordinates.Range) (B : ExtendedBackground) (A D Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  ∀ j, 5*r.K ≤ j → j ≤ r.R → mass r B A D Z f j < boundAt r n j

structure Consequences (r : Coordinates.Range) (B : ExtendedBackground)
    (A D Z : ℝ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) : Prop where
  high : StrictTop r B A D Z (labels hn hc)
  tree : bulkTreeCondition P B.T A (bulkK0 r.β)
  arms : bulkArmCondition P B.T A ⌊probeLog n⌋₊ r.C
  large : FanExtendedTree (bulkWeight P B.T A) (bulkWeight_symm P B.T A) ((n:ℝ)^(2:ℝ))
  pairs : ∀ e f : LocalEdge P, e.Adj f →
    Pins.weight B A e * Pins.weight B A f ≤ P.N^(1+r.p.deltaStar)

lemma consequences (l : Track B A P) (s : StrictTop r B A D₀ Z (labels hn hc))
    (t : Trees (Section3.total B A (labels hn hc)) (treeSize r) ((n:ℝ)^(1+r.δ')))
    (a : bulkArmCondition P B.T A ⌊probeLog n⌋₊ r.C) (u : r.δ' ≤ r.p.deltaStar) :
    Consequences r B A D₀ Z hn hc := by
  have z := reads_total B A hn hc
  have h := Real.rpow_le_rpow_of_exponent_le l.old (show 1+r.δ' ≤ (2:ℝ) by linarith [r.hu])
  refine ⟨s,?_,a,?_,?_⟩
  · intro D φ p w _
    rw [l.size]
    exact (tree_charge t (bulkWeight_symm P B.T A) z D p (Nat.add_le_add_right (Tree_B r) _) w).trans h
  · intro m k D φ p w
    exact (tree_charge t (bulkWeight_symm P B.T A) z D p
      (k.trans (Nat.add_le_add_right (Tree_N r) _)) w).trans h
  intro e f p
  rw [l.bill,l.bill,l.size]
  exact (adjacent z t (Tree_E r) e f p).trans
    (Real.rpow_le_rpow_of_exponent_le l.old (by linarith))

def Pressure (r : Coordinates.Range) (D₀ Z : ℝ) (n : ℕ) :=
  ∀ {B : ExtendedBackground} {A : ℝ} {P : GroupSystem n} (_l : Track B A P)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    control r B A D₀ Z (labels hn hc) → Consequences r B A D₀ Z hn hc

theorem pressure (r : Coordinates.Range) (u : r.δ' ≤ r.p.deltaStar) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → 5+4/D^2 ≤ r.C →
    ∀ᶠ n : ℕ in atTop, Pressure r D Z n := by
  have du := r.hd'.trans r.hu
  filter_upwards [small_tree29 r.hk r.hd du r.hd' (treeSize r),eventually_gt_atTop 0]
    with Z tree zp
  intro D dp dz c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (tree D dp),
    tendsto_natCast_atTop_atTop.eventually (rooted_arms29 r.hk r.hd du),
    tendsto_natCast_atTop_atTop.eventually (terminal_five r.R)] with n q p h
  intro B A P l hn hc bound
  let f := labels hn hc
  have v := l.total_nonneg f
  obtain ⟨w,t⟩ := l.stamp_data f
  have mp := Real.rpow_pos_of_pos (zero_lt_one.trans_le l.old) r.ζ
  refine consequences l ?_ (q _ mp _ v _ w t bound) ?_ u
  · exact h (Pins.actualF f r.ν) mp dp dz zp _ v _ w r.K r.hk
      (by
        have a := first_limit r (g:=5*r.K-1) (by have := r.hk; omega)
        have b := (rank_range29 r.hk r.hd du).2.2
        change 4*r.g ≤ r.R at b
        omega) r.δ bound
  intro i
  rw [l.size]
  exact (arms_bill i (reads_total B A hn hc) v _).trans
    ((p (Pins.actualF f r.ν) mp dp _ v _ w t bound i).trans
      (Real.rpow_le_rpow_of_exponent_le l.old c))

end
end CoulombR3.Section3.Stop
