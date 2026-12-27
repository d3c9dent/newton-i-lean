import CoulombR3.Section3.ConfirmRecord
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality
open PinMoment
open CoreGraph Lag Spread Residence


variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {n k : ℕ} {τ : Sym2 V → ℝ} {p q Q r₀ R C K A b t s d μ : ℝ}
    {r : Coordinates.Range} {U : Pins.Calibration} {P : GroupSystem n}
    {L₁ : TwoChords.Scene B V} {Z : V → PhasePoint} {Y : V → ℝ → PhasePoint}
    {X W : ℝ → PhasePoint}
    {Ω : Type} [MeasurableSpace Ω] {α β γ : ℝ≥0∞}

namespace Paper

variable {l : Level n K μ C} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {a : V → Fin n} {w : Grid n V} {M : TwoChords.Model V}

namespace Evidence
variable (h : Evidence l G S r B U A P O o a Y)
    (m : Binned (l.model w) G P a K)

lemma cap (w : Grid n V) (l : Level n K μ C)
    (v : Tight B X W s (thick μ n) (thin μ n) r₀) {c : ℝ}
    (le : r₀ ≤ c) :
    (l.model w).cap B X W s (ENNReal.ofReal (c / thin μ n)) := by
  intro i e f
  have u := (l.model w).width_ge i e f
  exact (v _ ((l.model w).rp.trans_le u) u).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right le l.cut.pos.le))

include h m in
lemma direct (adj : G.Adj x y) (hs : s ∈ Kick.span B) (sp : s ≤ P.t₁) :
    past B C ((l.model w).rate s(x,y)) (Y x) (Y y) s ∧
    (l.model w).cap B (Y x) (Y y) s ((l.model w).direct s(x,y)) := by
  let j := s(x,y)
  let M := l.model w
  change past B C (if l.direct then M.q j else 1) (Y x) (Y y) s ∧
    M.cap B (Y x) (Y y) s (ENNReal.ofReal
      (l.loss / ((if l.direct then M.q j else 1) * thin μ n)))
  by_cases b : l.direct = true
  · obtain ⟨e,i,o⟩ := h.test x y adj
    obtain ⟨_,v,t⟩ := h.kernel.direct (h.inside x) (h.inside y) i o (.inl (h.regime b))
      (m _ _ adj) (h.paths x) (h.paths y) s sp
    rw [Level.loss,ite_eq_left b,ite_eq_left b,show C/(M.q j*thin μ n) = C/M.q j/thin μ n by ring]
    exact ⟨v.past (h.paths x).motion (h.paths y).motion hs sp,cap w l t le_rfl⟩
  obtain ⟨v,t⟩ := h.kernel.all (h.inside x) (h.inside y)
    (h.inject.ne adj.ne) (h.paths x) (h.paths y) s sp
  rw [Level.loss,ite_eq_right b,ite_eq_right b,one_mul]
  exact ⟨v.past (h.paths x).motion (h.paths y).motion hs sp,cap w l t le_rfl⟩

include h m in
lemma high (fixed : Fixed l P S o a) (st : P.t₁ ≤ B.T) :
    Covers B P (l.model w) G S Y := by
  intro s hs
  have v : s ∈ Kick.span B := ⟨hs.1,hs.2.trans st⟩
  refine ⟨v,fun x y adj => h.direct m adj v hs.2,?_⟩
  intro x i y j ne
  obtain ⟨g,t,Q,p,q,r,c,u⟩ := fixed.law x
    (Finset.mem_compl.mp (Finset.mem_filter.mp i).1) y
    (Finset.mem_compl.mp (Finset.mem_filter.mp j).1) ne
  exact cap w l (h.kernel.fixed t u p q r (h.paths x) (h.paths y) s hs.2).2 c

lemma vacant : Fixed l P (Finset.univ : Finset V) o a :=
  ⟨fun x v => False.elim (v (Finset.mem_univ x))⟩

lemma low (h : Evidence l G Finset.univ r B U A P O o a Y)
    (b : Binned (l.model w) G P a K)
    (le : C*(n:ℝ)^(1/3:ℝ) ≤ l.fixed) (st : P.t₁ ≤ B.T) :
    AllCovers B P (l.model w) G Y := by
  intro s hs
  refine ⟨h.high b vacant st _ hs,?_⟩
  intro x y ne
  exact cap w l (h.kernel.all (h.inside x) (h.inside y) (h.inject.ne ne)
    (h.paths x) (h.paths y) s hs.2).2 le

end Evidence
end Paper

end
end CoulombR3.Section3.TwoChords
