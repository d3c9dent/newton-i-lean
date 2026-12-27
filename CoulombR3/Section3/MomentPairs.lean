import CoulombR3.Section3.MomentAdjacent
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


variable (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    {x : ℝ}
include L R

lemma together : Copies P Q :=
  ⟨L.table.h0,R.table.h0,L.table.size,R.table.size⟩

lemma pair_off (hx : L.Allowed e x) (hy : R.Allowed f x)
    (l : ¬ matched B u p e) (r : ¬ matched B u p f) :
    both e f (common P Q) (pin x) ≤ (n:ℝ)^(-p.chi/2) := by
  have a := (first_mono L.table.h0 (left (Q:=Q)) (Subset.refl _)).trans (L.off hx l)
  have b := (first_mono R.table.h0 (right (P:=P)) (Subset.refl _)).trans (R.off hy r)
  rw [L.table.size] at a
  rw [R.table.size] at b
  exact ((together L R).both_le e f measurableSet_Icc (Subset.refl _) _).trans
    (by unfold threshold at *; linarith)

lemma pair_on (hm : 1 ≤ M) (hx : L.Allowed e x) (hy : R.Allowed f x)
    (l : matched B u p e) (r : matched B u p f) (sc : fast p e) (tc : fast p f) :
    both e f (common P Q) (pin x) ≤ 4*constant u M ∧
    both e f (common P Q \ window p n (min P.t₁ Q.t₁) (pin x)) (pin x) ≤ hν p n := by
  have c := together L R
  constructor
  · have a := (first_mono L.table.h0 (left (Q:=Q)) (Subset.refl _)).trans (L.on hm hx l)
    have b := (first_mono R.table.h0 (right (P:=P)) (Subset.refl _)).trans (R.on hm hy r)
    exact (c.both_le e f measurableSet_Icc (Subset.refl _) _).trans (by linarith)
  let E := common P Q \ window p n (min P.t₁ Q.t₁) (pin x)
  have sub : E ⊆ common P Q := sdiff_subset
  have me : MeasurableSet E := measurableSet_Icc.diff (window_meas ..)
  have d (t) (h : t ∈ E) : hν p n/8 < |t-pin x| := not_le.mp fun u => h.2 ⟨h.1,u⟩
  have a := L.tail hx l sc me (sub.trans left) (by rw [L.table.size]; exact d)
  have b := R.tail hy r tc me (sub.trans right) (by rw [R.table.size]; exact d)
  rw [L.table.size] at a
  rw [R.table.size] at b
  exact (c.both_le e f me sub _).trans (by linarith)

lemma pair_charge {b : ℝ} (h : Pins.weight B A e ≤ P.N^b)
    (j : Pins.weight B A f ≤ Q.N^b) :
    charge e f (common P Q) ≤ 4*A*Real.log n*(n:ℝ)^b := by
  have a := (amount_bound L.table e (left (Q:=Q))).trans (mul_le_mul_of_nonneg_left h
    (mul_nonneg L.table.pos.le (log_pos_of_three_le L.table.large).le))
  have b' := (amount_bound R.table f (right (P:=P))).trans (mul_le_mul_of_nonneg_left j
    (mul_nonneg R.table.pos.le (log_pos_of_three_le R.table.large).le))
  rw [L.table.size] at a
  rw [R.table.size] at b'
  exact ((together L R).charge_le e f measurableSet_Icc (Subset.refl _)).trans (by linarith)

lemma prescribed_charge (h : (e.dStar B.Tbar).real univ ≤ P.N^(-p.a/2))
    (j : (f.dStar B.Tbar).real univ ≤ Q.N^(-p.a/2)) :
    charge e f (common P Q) ≤ 4*(n:ℝ)^(-p.a/2) := by
  have a := (amount_weak L.table e (left (Q:=Q))).trans h
  have b := (amount_weak R.table f (right (P:=P))).trans j
  rw [L.table.size] at a
  rw [R.table.size] at b
  exact ((together L R).charge_le e f measurableSet_Icc (Subset.refl _)).trans (by linarith)

end
end CoulombR3.Section3.PinMoment
