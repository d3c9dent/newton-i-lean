import CoulombR3.Section2.RoughOrderedShort

open Set SimpleGraph MeasureTheory Function
open scoped ENNReal Sym2

namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]
    (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)
    {a b : ℝ} (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V a b)
    (h0 : 0 ∈ Icc a b) (α : V → PhasePoint)

noncomputable def roughOrbit (p : V → RoughPin) (x : V) (t : ℝ) :=
  (roughArrayForest U hU root (g p) h0 ∅ p).vertexAt B h0 ((g p).integrable x) α x t

/-- Use Q identically zero on an ordinary path. On a path with one hard
edge, u and v are its parent and child, and the pin is indexed by v. -/
noncomputable def roughPathEvent (e : Sym2 V) (l r u v : V) (Q : RoughPin → ℝ)
    (T W C η : ℝ) : Set (V → RoughPin) :=
  let X := roughOrbit U hU root B g h0 α
  {p | (∀ x ∈ chordCycleVerts U hU e, ∀ t ∈ Icc a b, ‖(X p x t).2‖ ≤ W) ∧
    (∀ x, roughPathPin U hU root e x → ‖(p x).2.1‖ ≤ η) ∧
    ∃ t ∈ Icc 0 T, ‖(X p l t).1 - (X p r t).1‖ ≤ η ∧
      Q (p v) * |t-(p v).1| ≤ C * ‖(X p u t).1 - (X p v t).1‖ + η}

set_option maxHeartbeats 1400000 in
theorem roughPathEvent_measurable
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    (e : Sym2 V) (l r u v : V) {Q : RoughPin → ℝ} (hQ : Measurable Q)
    {T : ℝ} (hT : 0 ≤ T) (hb : T ≤ b) (W C η : ℝ) :
    MeasurableSet (roughPathEvent U hU root B g h0 α e l r u v Q T W C η) := by
  classical
  let X := roughOrbit U hU root B g h0 α
  have hm (x : V) (t : ℝ) (ht : t ∈ Icc a b) : Measurable fun p => X p x t :=
    B.pulse_flow_measurable (g := fun p => (g p).force x) (hg x)
      (fun p => (g p).integrable x) measurable_const measurable_const (fun _ => h0) (fun _ => ht)
      (rough_pulse_phase_measurable U hU root g hg B h0 ∅ id (fun _ => α)
        (fun y => measurable_pi_apply y) (fun _ => measurable_const) x)
  have hc (p : V → RoughPin) (x : V) : ContinuousOn (X p x) (Icc a b) :=
    (B.flow h0 ((g p).integrable x)).continuousOn _
  have hs (x : V) : MeasurableSet {p | ∀ t ∈ Icc a b, ‖(X p x t).2‖ ≤ W} := by
    let f (t : Icc a b) (p : V → RoughPin) := ENNReal.ofReal (‖(X p x t).2‖ - W)
    have hf (t : Icc a b) : Measurable (f t) :=
      ((hm x t t.property).snd.norm.sub measurable_const).ennreal_ofReal
    have hf' (p : V → RoughPin) : Continuous (fun t => f t p) :=
      ENNReal.continuous_ofReal.comp
        ((continuousOn_iff_continuous_domRestrict.mp (hc p x)).snd.norm.sub continuous_const)
    have h := measurable_iSup_of_lowerSemicontinuous hf (fun p => (hf' p).lowerSemicontinuous)
    have he : {p | ∀ t ∈ Icc a b, ‖(X p x t).2‖ ≤ W} = {p | (⨆ t, f t) p ≤ 0} := by
      ext p
      simp only [mem_ofPred_eq,iSup_apply,iSup_le_iff,Subtype.forall,f]
      simp only [nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero,sub_nonpos]
    rw [he]
    exact measurableSet_le h measurable_const
  have hsub : Icc 0 T ⊆ Icc a b := Icc_subset_Icc h0.1 hb
  let gap := fun p t => ‖(X p l t).1 - (X p r t).1‖
  let gate := fun (p : V → RoughPin) t =>
    Q (p v) * |t-(p v).1| - (C * ‖(X p u t).1 - (X p v t).1‖ + η)
  let E := (⋂ x ∈ chordCycleVerts U hU e, {p | ∀ t ∈ Icc a b, ‖(X p x t).2‖ ≤ W}) ∩
    ⋂ x, ⋂ _ : roughPathPin U hU root e x, {p : V → RoughPin | ‖(p x).2.1‖ ≤ η}
  have hE : MeasurableSet E :=
    (MeasurableSet.biInter (Finset.countable_toSet _) (fun x _ => hs x)).inter
      (MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply x).snd.fst.norm measurable_const)
  have he : roughPathEvent U hU root B g h0 α e l r u v Q T W C η =
      roughJointHit E T 0 η (fun _ => 0) gap gate := by
    ext p
    simp only [roughPathEvent,roughJointHit,mem_ofPred_eq,E,mem_inter_iff,mem_iInter,
      gap,gate,sub_nonpos,abs_nonneg,true_and,and_assoc,X]
    grind
  rw [he]
  refine roughJointHit_measurable hE hT measurable_const ?_ ?_ ?_ ?_
  · exact fun t ht => ((hm l t (hsub ht)).fst.sub (hm r t (hsub ht)).fst).norm
  · intro t ht
    exact ((hQ.comp (measurable_pi_apply v)).mul
      (measurable_const.sub (measurable_pi_apply v).fst).abs).sub
      ((measurable_const.mul ((hm u t (hsub ht)).fst.sub (hm v t (hsub ht)).fst).norm).add
        measurable_const)
  · exact fun p => ((hc p l).fst.sub (hc p r).fst).norm.mono hsub
  · intro p
    exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).abs).sub
      ((continuousOn_const.mul (((hc p u).fst.sub (hc p v).fst).norm.mono hsub)).add continuousOn_const)

set_option maxHeartbeats 1800000 in
theorem rough_short_family_bound
    (hg : ∀ x, Measurable fun z : (V → RoughPin) × ℝ => (g z.1).force x z.2)
    (hlocal : ∀ p q x, p x = q x →
      (∀ y (hy : 0 < U.dist root y), treeParent U hU root y hy = x → p y = q y) →
      (g p).force x = (g q).force x)
    {T N : ℝ} (hT : 0 ≤ T) (hb : T ≤ b) (hN : 1 ≤ N) (W C η : ℝ)
    {k : ℕ} (L : List (Sym2 V)) (hlen : L.length = 2*k)
    (horder : L.Pairwise fun e f => ∀ x ∈ chordCycleVerts U hU e,
      ∀ v ∈ chordCycleVerts U hU f, x ∉ (treePath U hU root v).support)
    (l r u v : Sym2 V → V) (Q : Sym2 V → RoughPin → ℝ)
    (hQ : ∀ e ∈ L, Measurable (Q e))
    (hmem : ∀ e ∈ L, let S := chordCycleVerts U hU e
      l e ∈ S ∧ r e ∈ S ∧ u e ∈ S ∧ v e ∈ S)
    (M : ℝ≥0∞) (hM : 1 ≤ M)
    (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)] (hν : ∀ x, ν x univ ≤ M) :
    let test := fun e => roughPathEvent U hU root B g h0 α e (l e) (r e) (u e) (v e) (Q e) T W C η
    (∀ e ∈ L, ∀ y, Measure.pi (fun x : Subtype (roughPathPin U hU root e) => ν x)
      (roughPinSection (roughPathPin U hU root e) y (test e)) ≤
        ENNReal.ofReal (roughDelta N ^ (1/3 : ℝ))) →
    Measure.pi ν (⋂ e ∈ L, test e) ≤ ENNReal.ofReal (N ^ (-roughD0 * k)) * M ^ Fintype.card V := by
  intro test hf
  have hm e (he : e ∈ L) : MeasurableSet (test e) :=
    roughPathEvent_measurable U hU root B g h0 α hg e _ _ _ _ (hQ e he) hT hb W C η
  have hkeep (e : Sym2 V) (he : e ∈ L) (p q : V → RoughPin)
      (heq : ∀ x ∈ chordCycleVerts U hU e, p x = q x ∧ ∀ t,
        roughOrbit U hU root B g h0 α p x t = roughOrbit U hU root B g h0 α q x t)
      (hp : p ∈ test e) : q ∈ test e := by
    obtain ⟨hl,hr,hu,hv⟩ := hmem e he
    obtain ⟨hs,hoff,t,ht,hgap,hsep⟩ := hp
    refine ⟨?_,?_,t,ht,?_,?_⟩
    · intro x hx s h
      rw [← (heq x hx).2 s]
      exact hs x hx s h
    · intro x hx
      rw [← (heq x hx.1).1]
      exact hoff x hx
    · rw [← (heq _ hl).2 t,← (heq _ hr).2 t]
      exact hgap
    · rw [← (heq _ hv).1,← (heq _ hu).2 t,← (heq _ hv).2 t]
      exact hsep
  refine (rough_ordered_short_integral U hU root B g h0 α hlocal test L horder hm hkeep
    _ M ENNReal.ofReal_ne_top hM ν hν hf).trans (mul_le_mul' ?_ le_rfl)
  have hd : 0 < roughDelta N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  rw [hlen,← ENNReal.ofReal_pow (Real.rpow_nonneg hd.le _),← Real.rpow_natCast,
    ← Real.rpow_mul hd.le,show (1/3 : ℝ) * ↑(2*k) = 2*(k : ℝ)/3 by push_cast; ring]
  exact ENNReal.ofReal_le_ofReal (disjoint_short_cycles_decay hN)

end CoulombR3.Section2
