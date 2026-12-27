import NewtonI.Spread.Payout
import NewtonI.Seed.Cycle

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


variable {S₀ : Finset (PairId A.n)}

def Funded (P : Trial A) (e : PairId A.n) (Y : Set ℝ) :=
  MeasurableSet Y ∧ P.eventW e / 20 ≤ (P.eventμ e).real Y

lemma qualify (P : Trial A) (e : PairId A.n) (x y : ℝ)
    (h : x ∈ Icc 0 1) (i : y ∈ Icc 0 1) (wide : 1/20 ≤ y-x) :
    Funded P e (quantileInterval P.eventQ e x y) := by
  refine ⟨measurableSet_Icc,?_⟩
  let _ := P.event_finite e
  let q := P.eventQ e
  have sub : Iic (q y) ⊆ Iic (q x) ∪ quantileInterval P.eventQ e x y := by
    intro u hu
    by_cases b : u ≤ q x
    · exact .inl b
    exact .inr ⟨(not_le.mp b).le,hu⟩
  have r₁ := (measureReal_mono (μ:=P.eventμ e) sub).trans (measureReal_union_le _ _)
  have lo : (P.eventμ e).real (Iic (q x)) = x*P.eventW e := (P.G.extra _).quantile_mass h
  have hi : (P.eventμ e).real (Iic (q y)) = y*P.eventW e := (P.G.extra _).quantile_mass i
  rw [lo,hi] at r₁
  linarith only [r₁,mul_le_mul_of_nonneg_right wide (P.event_pos e).le]

structure Windows (P : Trial A) (S : Finset (PairId A.n)) where
  outer : PairId A.n
  inner : PairId A.n
  left : outer ∈ S
  right : inner ∈ S
  diff : outer ≠ inner
  first : Set ℝ
  second : Set ℝ
  funded : Funded P outer first
  other : Funded P inner second
  mid : second ⊆ P.interquartile (P.label inner)
  gap : ∀ t ∈ first, ∀ u ∈ second, P.span S / 3 ≤ |u-t|

theorem windows (P : Trial A) (cy : loopSet ⊤ S₀) :
    Nonempty (Windows P S₀) := by
  have m := P.event_mono
  obtain ⟨e,u,f,v,ne,l⟩ := P.lemma_span cy
  rcases l with l|l
  · refine ⟨⟨e,f,u,v,ne,_,_,qualify P _ (1/10) (1/5) (by norm_num) (by norm_num)
      (by norm_num),qualify P _ (1/2) (3/5) (by norm_num) (by norm_num)
      (by norm_num),Icc_subset_Icc ((m f) (by norm_num : (1/4:ℝ) ≤ 1/2))
        ((m f) (by norm_num : (3/5:ℝ) ≤ 3/4)),?_⟩⟩
    exact fun t mt s ms => (l _ mt _ ms).trans (le_abs_self _)
  refine ⟨⟨e,f,u,v,ne,_,_,qualify P _ (4/5) (9/10) (by norm_num) (by norm_num)
    (by norm_num),qualify P _ (2/5) (1/2) (by norm_num) (by norm_num)
    (by norm_num),Icc_subset_Icc ((m f) (by norm_num : (1/4:ℝ) ≤ 2/5))
      ((m f) (by norm_num : (1/2:ℝ) ≤ 3/4)),?_⟩⟩
  intro t mt s ms
  rw [abs_sub_comm]
  exact (l _ mt _ ms).trans (le_abs_self _)

namespace Windows
variable (w : Windows P S₀)

def target (j : PairId A.n) :=
  if j = w.outer then w.first else if j = w.inner then w.second
  else P.interquartile (P.label j)

lemma outer_eq : w.target w.outer = w.first := ite_eq_left rfl
lemma inner_eq : w.target w.inner = w.second := by simp [target,w.diff.symm]
lemma paid (j : PairId A.n) : Funded P j (w.target j) := by
  by_cases p : j = w.outer
  · rw [p,w.outer_eq]; exact w.funded
  by_cases h : j = w.inner
  · rw [h,w.inner_eq]; exact w.other
  rw [target,ite_eq_right p,ite_eq_right h]
  exact ⟨measurableSet_Icc,(div_le_div_of_nonneg_left (P.event_pos j).le
    (show (0:ℝ) < 2 by norm_num) (by norm_num)).trans (P.interquartile_mass _)⟩

def book (J : Full A.n) (sz : J.edgeSet.ncard ≤ Mp) : P.Prescribed Mp :=
  ⟨Reduction.edges J,w.target,(card_edges J).le.trans sz,
    fun j _ => (w.paid j).1, fun j _ => (w.paid j).2⟩

lemma compatible {J : Full A.n} (sz : J.edgeSet.ncard ≤ Mp) {iq : PairId A.n → Prop}
    (x : ¬iq w.outer) : P.CompatibleIQ (w.book J sz) iq := by
  intro j _ h
  change w.target j ⊆ _
  by_cases m : j = w.outer
  · exact False.elim (x (m ▸ h))
  by_cases k : j = w.inner
  · rw [k,w.inner_eq];exact w.mid
  rw [target,ite_eq_right m,ite_eq_right k]

end Windows

end
end NewtonI.Spread
