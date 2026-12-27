import CoulombR3.Section3.MomentForest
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

/-- Each history may extend the recorded pins independently. A synchronized
chord only sees the measured path. -/
theorem sync_shared {l₀ r₀ : Times n} (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    (al : Alignment P B u p A K) (ar : Alignment Q B u p A K)
    (size : SyncBudget p u k K A d a v n) (hv : v ≤ p.nu)
    (l : Reading L H hn hc k S l₀) (r : Reading R H hn hc' k S r₀)
    (pl : EqOn l₀ t S) (pr : EqOn r₀ t S)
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
    rw [c.np,pl (sync _ m ne)] at f₁
    rw [c.nq,pr (sync _ m ne)] at f₂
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


/-- Outside the physical time interval one can leave a pin unrecorded.
The ordinary deletion estimate is independent of that entry. -/
structure Measured (B : ExtendedBackground) (u : Calibration) (p₁ p : LocalTestParams)
    (A M v a b : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (hc' : Q.cls = fun _ => 0) (k : ℕ) (S : Set (Sym2 (Fin n))) (t : Times n) : Prop where
  forest : ∀ j ∈ H.edgeSet, -1 ≤ t j →
    let e := labels hn hc j
    let f := labels hn hc' j
    let W := window p n (min P.t₁ Q.t₁) (pin (t j))
    P.N^(-(1/3:ℝ)+v) < e.initialScale → Q.N^(-(1/3:ℝ)+v) < f.initialScale →
    (matched B u p e ↔ matched B u p f) →
    (¬matched B u p e → both e f (common P Q) (pin (t j)) ≤ (n:ℝ)^(-p.chi/2)) ∧
    (matched B u p e → both e f (common P Q) (pin (t j)) ≤ 4*constant u M ∧
      both e f (common P Q \ W) (pin (t j)) ≤ (n:ℝ)^(-p.nu) ∧
      ∑ i ∈ touching j, charge (labels hn hc i) (labels hn hc' i) W ≤ 4*(n:ℝ)^(-10*p.chi))
  deleted : ∀ j ∈ H.edgeSet,
    let e := labels hn hc j
    let f := labels hn hc' j
    (Pins.weight B A e ≤ P.N^(-a) → Pins.weight B A f ≤ Q.N^(-a) →
      charge e f (common P Q) ≤ 4*A*Real.log n*(n:ℝ)^(-a)) ∧
    (Pins.weight B A e ≤ P.N^b → Pins.weight B A f ≤ Q.N^b →
      charge e f (common P Q) ≤ 4*A*Real.log n*(n:ℝ)^b ∧ regularAt p₁ e f) ∧
    ((e.dStar B.Tbar).real univ ≤ P.N^(-p.a/2) → (f.dStar B.Tbar).real univ ≤ Q.N^(-p.a/2) →
      charge e f (common P Q) ≤ 4*(n:ℝ)^(-p.a/2))
  chord : ∀ C j, Chord B A a H hn hc C j → Chord B A a H hn hc' C j →
    C.card ≤ k → synchronized H S C j →
    (∀ i ∈ C.erase j, P.N^(-(1/3:ℝ)+v) < (edge H hn hc i).initialScale ∧
      Q.N^(-(1/3:ℝ)+v) < (edge H hn hc' i).initialScale) ∧
    pathIntegral t H hn hc hc' C j ≤ (n:ℝ)^(-3*a/2)

theorem measured {l₀ r₀ : Times n} (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    {p₁ : LocalTestParams} {S : Set (Sym2 (Fin n))} {t : Times n} {b : ℝ}
    (hm : 1 ≤ M) (al : Alignment P B u p A K) (ar : Alignment Q B u p A K)
    (size : SyncBudget p u k K A d a v n) (hv : v ≤ p.nu)
    (ord : Ordinary p₁ B A P Q) (hb : b < 1/10)
    (l : Reading L H hn hc k S l₀) (r : Reading R H hn hc' k S r₀)
    (pl : EqOn l₀ t S) (pr : EqOn r₀ t S)
    (el : ∀ j ∈ H.edgeSet, -1 ≤ t j → l₀ j = t j)
    (er : ∀ j ∈ H.edgeSet, -1 ≤ t j → r₀ j = t j)
    (g : ∀ j ∈ H.edgeSet, P.N^(-(1/3:ℝ)+v) < (labels hn hc j).initialScale →
      fast p (labels hn hc j))
    (g' : ∀ j ∈ H.edgeSet, Q.N^(-(1/3:ℝ)+v) < (labels hn hc' j).initialScale →
      fast p (labels hn hc' j)) :
    Measured B u p₁ p A M v a b H hn hc hc' k S t := by
  constructor
  · intro j hj vis e f W h h' same
    have x := l.time j hj
    have y := r.time j hj
    rw [el j hj vis] at x
    rw [er j hj vis] at y
    refine ⟨fun z => pair_off L R x y z (mt same.mpr z), ?_⟩
    intro z
    have a' := g j hj h
    have b' := g' j hj h'
    have q := pair_on L R hm x y z (same.mp z) a' b'
    exact ⟨q.1,q.2,adjacent_both L R hn hc hc' j x y z (same.mp z) a' b'⟩
  · exact fun j hj => removed L R ord hn hc hc' j (by simpa using H.edgeSet_subset hj) hb
  · exact fun _ _ => sync_shared L R al ar size hv l r pl pr

end
end CoulombR3.Section3.PinMoment
