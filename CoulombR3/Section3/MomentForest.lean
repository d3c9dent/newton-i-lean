import CoulombR3.Section3.MomentPath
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

/-- The bounds are simultaneous for all choices of the nonpaired forest and
all deletions, so its particular orientation does not enter here. -/
structure Estimates (B : ExtendedBackground) (u : Calibration) (p₁ p : LocalTestParams)
    (A M v a b : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (hc' : Q.cls = fun _ => 0) (k : ℕ) (S : Set (Sym2 (Fin n))) (t : Times n) : Prop where
  forest : ∀ j ∈ H.edgeSet,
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

theorem estimates (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    {p₁ : LocalTestParams} {S : Set (Sym2 (Fin n))} {t : Times n} {b : ℝ}
    (hm : 1 ≤ M) (al : Alignment P B u p A K) (ar : Alignment Q B u p A K)
    (size : SyncBudget p u k K A d a v n) (hv : v ≤ p.nu)
    (ord : Ordinary p₁ B A P Q) (hb : b < 1/10)
    (l : Reading L H hn hc k S t) (r : Reading R H hn hc' k S t)
    (g : ∀ j ∈ H.edgeSet, P.N^(-(1/3:ℝ)+v) < (labels hn hc j).initialScale →
      fast p (labels hn hc j))
    (g' : ∀ j ∈ H.edgeSet, Q.N^(-(1/3:ℝ)+v) < (labels hn hc' j).initialScale →
      fast p (labels hn hc' j)) :
    Estimates B u p₁ p A M v a b H hn hc hc' k S t := by
  constructor
  · intro j hj e f W h h' same
    have x := l.time j hj
    have y := r.time j hj
    refine ⟨fun z => pair_off L R x y z (mt same.mpr z), ?_⟩
    intro z
    have a' := g j hj h
    have b' := g' j hj h'
    have q := pair_on L R hm x y z (same.mp z) a' b'
    exact ⟨q.1,q.2,adjacent_both L R hn hc hc' j x y z (same.mp z) a' b'⟩
  · exact fun j hj => removed L R ord hn hc hc' j (by simpa using H.edgeSet_subset hj) hb
  · exact fun _ _ => syncmoment L R al ar size hv l r

end
end CoulombR3.Section3.PinMoment
