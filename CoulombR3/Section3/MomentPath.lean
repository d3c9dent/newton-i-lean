import CoulombR3.Section3.MomentReading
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

variable {S : Set (Sym2 (Fin n))} {t : Times n}

def pathIntegral (t : Times n) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (hc' : Q.cls = fun _ => 0) (C : Finset (Sym2 H.verts)) (j : Sym2 H.verts) :=
  ∫ z in common P Q, ∑ i ∈ C.erase j,
    |z-pin (t (embedEdge H i))| * sec (edge H hn hc j) (edge H hn hc' j) z

theorem syncmoment (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    (al : Alignment P B u p A K) (ar : Alignment Q B u p A K)
    (size : SyncBudget p u k K A d a v n) (hv : v ≤ p.nu)
    (l : Reading L H hn hc k S t) (r : Reading R H hn hc' k S t)
    (ch : Chord B A a H hn hc C j) (ch' : Chord B A a H hn hc' C j)
    (cnt : C.card ≤ k) (sync : synchronized H S C j) :
    (∀ i ∈ C.erase j, P.N^(-(1/3:ℝ)+v) < (edge H hn hc i).initialScale ∧
      Q.N^(-(1/3:ℝ)+v) < (edge H hn hc' i).initialScale) ∧
    pathIntegral t H hn hc hc' C j ≤ (n:ℝ)^(-3*a/2) := by
  have c := together L R
  have s : SyncBudget p u k K A d a v P.N := by rw [c.np]; exact size
  have s' : SyncBudget p u k K A d a v Q.N := by rw [c.nq]; exact size
  have one := fun i (m : i ∈ C) (ne : i ≠ j) => ch.single L al s hv l cnt sync m ne
  have two := fun i (m : i ∈ C) (ne : i ≠ j) => ch'.single R ar s' hv r cnt sync m ne
  constructor
  · intro i h
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp h
    exact ⟨(one i m ne).1,(two i m ne).1⟩
  let x := fun i => pin (t (embedEdge H i))
  let e := edge H hn hc j
  let f := edge H hn hc' j
  have per (i) (h : i ∈ C.erase j) :
      both e f (common P Q) (x i) ≤ 4*perPin p K A d a n := by
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp h
    have f₁ := (first_mono L.table.h0 (left (Q:=Q)) (Subset.refl _)).trans (one i m ne).2
    have f₂ := (first_mono R.table.h0 (right (P:=P)) (Subset.refl _)).trans (two i m ne).2
    rw [c.np] at f₁
    rw [c.nq] at f₂
    exact (c.both_le e f measurableSet_Icc (Subset.refl _) (x i)).trans (by
      unfold x e f
      linarith)
  have ig (i) (_ : i ∈ C.erase j) : IntegrableOn (fun z => |z-x i| * sec e f z) (common P Q) :=
    (((continuousOn_id.sub continuousOn_const).abs).mul (c.cont e f)).integrableOn_compact isCompact_Icc
  unfold pathIntegral
  rw [integral_finsetSum _ ig]
  apply (Finset.sum_le_sum per).trans
  have nn := perPin_nn (a:=a) (d:=d) p al.pos L.table.pos
    (show (3:ℝ) ≤ n by exact_mod_cast hn)
  rw [Finset.sum_const,nsmul_eq_mul]
  have bound : ((C.erase j).card:ℝ) ≤ (k:ℝ) :=
    by exact_mod_cast (Finset.card_erase_le (s:=C) (a:=j)).trans cnt
  exact (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 4*perPin p K A d a n)).trans
    (by rw [← mul_assoc,mul_comm (k:ℝ)]; exact size.total)

end
end CoulombR3.Section3.PinMoment
