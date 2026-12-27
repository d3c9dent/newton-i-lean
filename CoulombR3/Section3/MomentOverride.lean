import CoulombR3.Section3.MomentSwitch
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}

open Reduction.Blocks
variable {H : Full n} {C : Finset (Sym2 H.verts)} {j : Sym2 H.verts} {a v K : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {k : ℕ}

theorem switched {l₀ r₀ : Times n} (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    {p₁ : LocalTestParams} {S : Set (Sym2 (Fin n))} {t : Times n} {b : ℝ}
    (hm : 1 ≤ M) (al : Alignment P B u p A K) (ar : Alignment Q B u p A K)
    (size : SyncBudget p u k K A d a v n) (hv : v ≤ p.nu)
    (ord : Ordinary p₁ B A P Q) (hb : b < 1/10)
    (l : Reading L H hn hc k S l₀) (r : Reading R H hn hc' k S r₀)
    (pl : EqOn l₀ t S) (pr : EqOn r₀ t S)
    (ok : Gate u p n)
    (el : ∀ j ∈ H.edgeSet, -1 ≤ t j → L.Relaxed (labels hn hc j) (t j))
    (er : ∀ j ∈ H.edgeSet, -1 ≤ t j → R.Relaxed (labels hn hc' j) (t j))
    (g : ∀ j ∈ H.edgeSet, P.N^(-(1/3:ℝ)+v) < (labels hn hc j).initialScale →
      fast p (labels hn hc j))
    (g' : ∀ j ∈ H.edgeSet, Q.N^(-(1/3:ℝ)+v) < (labels hn hc' j).initialScale →
      fast p (labels hn hc' j)) :
    Measured B u p₁ p A M v a b H hn hc hc' k S t := by
  constructor
  · intro j hj vis e f W h h' same
    have x₀ := el j hj vis
    have y₀ := er j hj vis
    constructor
    · intro z
      have a₀ := (first_mono L.table.h0 (left (Q:=Q)) (Subset.refl _)).trans
        (L.relaxed_off x₀ z)
      have b₀ := (first_mono R.table.h0 (right (P:=P)) (Subset.refl _)).trans
        (R.relaxed_off y₀ (mt same.mpr z))
      rw [L.table.size] at a₀
      rw [R.table.size] at b₀
      refine ((together L R).both_le e f measurableSet_Icc (Subset.refl _) _).trans ?_
      unfold threshold at a₀ b₀
      change first e _ _ ≤ _ at a₀
      change first f _ _ ≤ _ at b₀
      linarith only [a₀,b₀]
    intro z
    have a' := g j hj h
    have b' := g' j hj h'
    have x := L.relaxed_on ok x₀ z a'
    have y := R.relaxed_on ok y₀ (same.mp z) b'
    have q := pair_on L R hm x y z (same.mp z) a' b'
    exact ⟨q.1,q.2,adjacent_both L R hn hc hc' j x y z (same.mp z) a' b'⟩
  · exact fun j hj => removed L R ord hn hc hc' j (by simpa using H.edgeSet_subset hj) hb
  · exact fun _ _ => sync_shared L R al ar size hv l r pl pr

end
end CoulombR3.Section3.PinMoment
