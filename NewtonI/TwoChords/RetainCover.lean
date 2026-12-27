-- Adapted from CoulombR3/Section3/RetainCover.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.RetainSeries
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section3.TwoChords (many_marks separate)
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

variable {M : Model V} {L₁ : Scene B V} {l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G} {R : ℝ}
    {P : V → PhasePoint} {Y : V → ℝ → PhasePoint} {J : Set ℝ}
    {Ω : Type} [MeasurableSpace Ω] {α β : ℝ≥0∞}
namespace Model

variable {R₁ : ℝ} {h : CoulombR3.Section3.Lag.Circuit V} {P₀ : l.rim → PhasePoint}
    {H₀ : l.rim → ℝ}

variable (g : Twice G) (rd : M.ready (allFree data V) G Finset.univ)
    (count : Fintype.card V ≤ k) (hc : 4 ≤ M.C) (fit : ∀ e, M.p e ≤ M.C * M.q e)
    (big : 0 ≤ R) (pd : 0 < d)

lemma from_wide (k : 4 ≤ M.C) (pd : 0 < d) (h : Wide l.arcs τ d)
    (b : P ∈ boxPhase R V) :
    M.stamped G.edgeFinset (M.strict B G (fun i => path B L (P i)))
        (fun i => path B L (P i)) τ ≤
      sumBands d (fun t => M.band B L l R t P) τ := by
  by_cases h₀ : M.stamped G.edgeFinset (M.strict B G (fun i => path B L (P i)))
      (fun i => path B L (P i)) τ = 0
  · rw [h₀];exact bot_le
  obtain ⟨n,x,t⟩ := by_ring k pd h b h₀
  exact band_lower x t

lemma cover_times (hc : 4 ≤ M.C) (pd : 0 < d) {l l' : CoulombR3.Section3.TwoChords.CoreGraph.Ring G}
    (s : E ⊆ l.arcs ∪ l'.arcs) (q : ∃ e, e ∈ l.arcs ∧ e ∈ l'.arcs)
    (data : RoughFieldData B.Tbar B.T) (R : ℝ) (P : V → PhasePoint) :
    timeMass G.edgeFinset (M.lowPoint B data.field G E R d P) ≤
      sumBands (d/2) (M.bandMajor data l R) P +
        sumBands (d/2) (M.bandMajor data l' R) P := by
  let U := fun a : CoulombR3.Section3.TwoChords.CoreGraph.Ring G => sumBands (d/2) (fun t => M.band B data.field a R t P)
  have m : Measurable (U l) := sumBands_m (fun _ => band_m ..)
  have h (τ) : M.lowPoint B data.field G E R d P τ ≤ U l τ + U l' τ := by
    simp only [lowPoint]
    split
    next w =>
      rcases w.2.split s q with a|a
      · exact le_add_right (from_wide hc (by positivity) a w.1)
      exact le_add_left (from_wide hc (by positivity) a w.1)
    exact bot_le
  refine le_trans ?_ (add_le_add (M.time_bands data l R (d/2) P) (M.time_bands data l' R (d/2) P))
  unfold timeMass lmarginal
  rw [←lintegral_add_left (show Measurable (fun t => U l (updateFinset 0 G.edgeFinset t))
    from m.comp measurable_updateFinset)]
  exact lintegral_mono fun _ => h _

def lowConst (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ) (k : ℕ) :=
  (∑ i ∈ Finset.range (k+1), ENNReal.ofReal (NewtonI.Lag.constant B L C R i)) *
    (2 * ENNReal.ofReal (price B C)^k)

lemma lowConst_fin (B : Coarse.Kit) (L : RoughSpatialField) (C R : ℝ) (k : ℕ) :
    lowConst B L C R k ≠ ⊤ := by
  exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))

include g rd count hc fit big in
lemma phase_band (l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G) (p : 0 < d) (t : d ≤ 1) :
    ∫⁻ P, M.bandMajor data l R d P ≤
      lowConst B data.field M.C R k * M.fee * ENNReal.ofReal d⁻¹ := by
  have sf : Scales M.C (M.p ∘ l.label) (M.q ∘ l.label) :=
    ⟨by linarith,fun i => M.pp _, fun i => M.qp _,fun i => fit _,
      fun i => (M.qt _).trans (by linarith)⟩
  have ly := (NewtonI.Lag.l_lag sf big data l.circ p t).2
  rw [div_eq_mul_inv,ENNReal.ofReal_mul' (by positivity)] at ly
  have i : Fintype.card l.rim ∈ Finset.range (k+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Fintype.card_le_of_injective
      (fun i : l.rim => i.val) Subtype.val_injective).trans count))
  have y : l.rimᶜ.card ≤ k := (Finset.card_le_univ _).trans count
  have e := Finset.single_le_sum
    (f := fun i => ENNReal.ofReal (NewtonI.Lag.constant B data.field M.C R i)) (fun _ _ => bot_le) i
  have c : M.bill B ^ l.rimᶜ.card ≤ M.bill B ^ k :=
    pow_le_pow_right₀ (M.bill_one B) y
  refine (phase_slice g rd l R d).trans ((mul_le_mul'
    (ly.trans (mul_le_mul' e le_rfl)) (mul_le_mul'
    (mul_le_mul' le_rfl c) le_rfl)).trans_eq ?_)
  unfold lowConst bill
  ac_rfl
end Model

end
end NewtonI.TwoChords
