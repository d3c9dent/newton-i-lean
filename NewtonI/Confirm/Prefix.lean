-- Adapted from CoulombR3/Section3/ConfirmPrefix.lean for Newton prefixes.
import NewtonI.Confirm.Record
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open FirstEquality
open CoulombR3.Section3.TwoChords.CoreGraph
open CoulombR3.Section3.Lag (box box_mem box_m)
open NewtonI.Lag
open CoulombR3.Section3.Spread
open NewtonI.TwoChords.Residence
open CoulombR3.Section3.TwoChords.Residence (base thick thin)
open CoulombR3.Section3.TwoChords.Paper (speed speed_pos speed_top Slots)
open NewtonI.Timing
open NewtonI.Physical (Trial)


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K b t s d μ : ℝ}
    {A : Cover.Family} {P : Trial A}
    {L₁ : NewtonI.TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level A.n K μ C} {O : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
    {a : V → Fin A.n} {w : Grid A.n V} {M : NewtonI.TwoChords.Model V}

namespace Evidence
variable (h : Evidence l G S B P O o a Y)
    (m : Binned (l.model w) G P a K)

lemma cap (w : Grid A.n V) (l : Level A.n K μ C)
    (v : Tight B X W s (thick μ A.n) (thin μ A.n) r₀) {c : ℝ}
    (le : r₀ ≤ c) :
    (l.model w).cap B X W s (ENNReal.ofReal (c / thin μ A.n)) := by
  intro i e f
  have u := (l.model w).width_ge i e f
  exact (v _ ((l.model w).rp.trans_le u) u).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right le l.cut.pos.le))

include h m in
lemma direct (adj : G.Adj x y) (hs : s ∈ B.interval) (sp : s ≤ P.P.s) :
    past B C ((l.model w).rate s(x,y)) (Y x) (Y y) s ∧
    (l.model w).cap B (Y x) (Y y) s ((l.model w).direct s(x,y)) := by
  let j := s(x,y)
  let M := l.model w
  change past B C (if l.direct then M.q j else 1) (Y x) (Y y) s ∧
    M.cap B (Y x) (Y y) s (ENNReal.ofReal
      (l.loss / ((if l.direct then M.q j else 1) * thin μ A.n)))
  by_cases b : l.direct = true
  · obtain ⟨e,i,o⟩ := h.test x y adj
    obtain ⟨_,v,t⟩ := h.kernel.direct (h.inside x) (h.inside y) i o (.inl (h.regime b))
      (m _ _ adj) (h.paths x) (h.paths y) s sp
    rw [Level.loss,ite_eq_left b,ite_eq_left b,show C/(M.q j*thin μ A.n) = C/M.q j/thin μ A.n by ring]
    exact ⟨v.past (h.paths x).motion (h.paths y).motion hs sp,cap w l t le_rfl⟩
  obtain ⟨v,t⟩ := h.kernel.all (h.inside x) (h.inside y)
    (h.inject.ne adj.ne) (h.paths x) (h.paths y) s sp
  rw [Level.loss,ite_eq_right b,ite_eq_right b,one_mul]
  exact ⟨v.past (h.paths x).motion (h.paths y).motion hs sp,cap w l t le_rfl⟩

include h m in
lemma high (fixed : Fixed l P S o a) (st : P.P.s ≤ B.T) :
    Covers B P (l.model w) G S Y := by
  intro s hs
  have v : s ∈ B.interval := ⟨hs.1,hs.2.trans st⟩
  refine ⟨v,fun x y adj => h.direct m adj v hs.2,?_⟩
  intro x i y j ne
  obtain ⟨g,t,Q,p,q,r,c,u⟩ := fixed.law x
    (Finset.mem_compl.mp (Finset.mem_filter.mp i).1) y
    (Finset.mem_compl.mp (Finset.mem_filter.mp j).1) ne
  exact cap w l (h.kernel.fixed t u p q r (h.paths x) (h.paths y) s hs.2).2 c

lemma vacant : Fixed l P (Finset.univ : Finset V) o a :=
  ⟨fun x v => False.elim (v (Finset.mem_univ x))⟩

lemma low (h : Evidence l G Finset.univ B P O o a Y)
    (b : Binned (l.model w) G P a K)
    (le : C*(A.n:ℝ)^(1/3:ℝ) ≤ l.fixed) (st : P.P.s ≤ B.T) :
    AllCovers B P (l.model w) G Y := by
  intro s hs
  refine ⟨h.high b vacant st _ hs,?_⟩
  intro x y ne
  exact cap w l (h.kernel.all (h.inside x) (h.inside y) (h.inject.ne ne)
    (h.paths x) (h.paths y) s hs.2).2 le

end Evidence
end Paper

end
end NewtonI.TwoChords
