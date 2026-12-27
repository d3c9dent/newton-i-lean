import CoulombR3.Section2.RoughFromPack

open Set SimpleGraph MeasureTheory
open scoped ENNReal Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1000000 in
theorem rough_remove_block (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)]
    (free : V → Prop) [DecidablePred free] {E F : Set (V → RoughPin)}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hkeep : ∀ p q, (∀ x, ¬ free x → p x = q x) → p ∈ F → q ∈ F)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (hf : ∀ y, Measure.pi (fun x : Subtype free => ν x)
      (roughPinSection free y E) ≤ c) :
    Measure.pi ν (E ∩ F) ≤ c * Measure.pi
      (fun x => if free x then Measure.dirac (0 : RoughPin) else ν x) F := by
  classical
  let μ x := if free x then Measure.dirac (0 : RoughPin) else ν x
  haveI : ∀ x, IsFiniteMeasure (μ x) := fun x => by unfold μ; split <;> infer_instance
  have he : (fun x : {x // ¬ free x} => μ x) = fun x => ν x.val := by
    funext x
    simp [μ,x.property]
  change _ ≤ c * Measure.pi μ F
  rw [roughPi_apply_sections ν free (hE.inter hF),roughPi_apply_sections μ free hF,he,
    ← lintegral_const_mul' _ _ hc]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases h : (roughPinSection free y (E ∩ F)).Nonempty
  · obtain ⟨p,hp⟩ := h
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free
    have eq (q : Subtype free → RoughPin) (x : V) (hx : ¬ free x) :
        e.symm (q,y) x = y ⟨x,hx⟩ :=
      congrArg (fun z : (Subtype free → RoughPin) × ({x // ¬ free x} → RoughPin) =>
        z.2 ⟨x,hx⟩) (e.apply_symm_apply (q,y))
    have hfull : roughPinSection free y F = univ := by
      apply eq_univ_of_forall
      intro q
      exact hkeep (e.symm (p,y)) (e.symm (q,y))
        (fun x hx => (eq p x hx).trans (eq q x hx).symm) hp.2
    rw [hfull,Measure.pi_univ]
    have hm (x : Subtype free) : μ x univ = 1 := by simp [μ,x.property]
    simp only [hm,Finset.prod_const_one,mul_one]
    exact (measure_mono (show roughPinSection free y (E ∩ F) ⊆ roughPinSection free y E
      from fun _ h => h.1)).trans (hf y)
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le

variable (U : SimpleGraph V) (hU : U.IsTree) [DecidableRel U.Adj] (root : V)

def roughPathPin (e : Sym2 V) (v : V) : Prop :=
  v ∈ chordCycleVerts U hU e ∧ ∃ h : 0 < U.dist root v,
    treeParent U hU root v h ∈ chordCycleVerts U hU e

noncomputable instance roughPathPinDec (e : Sym2 V) : DecidablePred (roughPathPin U hU root e) :=
  Classical.decPred _

set_option maxHeartbeats 1600000 in
theorem rough_ordered_short_integral {a b : ℝ}
    (B : RoughSpatialField) (g : (V → RoughPin) → RoughVertexForces V a b)
    (h0 : 0 ∈ Icc a b) (α : V → PhasePoint)
    (hlocal : ∀ p q x, p x = q x →
      (∀ y (hy : 0 < U.dist root y), treeParent U hU root y hy = x → p y = q y) →
      (g p).force x = (g q).force x)
    (test : Sym2 V → Set (V → RoughPin)) (L : List (Sym2 V))
    (horder : L.Pairwise fun e f => ∀ x ∈ chordCycleVerts U hU e,
      ∀ v ∈ chordCycleVerts U hU f, x ∉ (treePath U hU root v).support)
    (hm : ∀ e ∈ L, MeasurableSet (test e))
    (htest : ∀ e ∈ L, ∀ p q,
      (∀ x ∈ chordCycleVerts U hU e, p x = q x ∧ ∀ t,
        (roughArrayForest U hU root (g p) h0 ∅ p).vertexAt B h0 ((g p).integrable x) α x t =
        (roughArrayForest U hU root (g q) h0 ∅ q).vertexAt B h0 ((g q).integrable x) α x t) →
      p ∈ test e → q ∈ test e)
    (c M : ℝ≥0∞) (hc : c ≠ ⊤) (hM : 1 ≤ M)
    (ν : V → Measure RoughPin) [∀ x, IsFiniteMeasure (ν x)] (hν : ∀ x, ν x univ ≤ M)
    (hf : ∀ e ∈ L, ∀ y, Measure.pi (fun x : Subtype (roughPathPin U hU root e) => ν x)
      (roughPinSection (roughPathPin U hU root e) y (test e)) ≤ c) :
    Measure.pi ν (⋂ e ∈ L, test e) ≤ c ^ L.length * M ^ Fintype.card V := by
  classical
  induction L generalizing ν with
  | nil =>
    simp only [List.not_mem_nil,iInter_of_empty,iInter_univ,List.length_nil,pow_zero,one_mul]
    refine (measure_mono (subset_univ _)).trans ?_
    rw [Measure.pi_univ]
    simpa using Finset.prod_le_prod' (s := Finset.univ) (fun x _ => hν x)
  | cons e L ih =>
    obtain ⟨he,hl⟩ := List.pairwise_cons.mp horder
    let free := roughPathPin U hU root e
    let μ (x : V) := if free x then Measure.dirac (0 : RoughPin) else ν x
    haveI : ∀ x, IsFiniteMeasure (μ x) := fun x => by unfold μ; split <;> infer_instance
    have hμ x : μ x univ ≤ M := by
      unfold μ
      split
      · simpa using hM
      · exact hν x
    have outside (f : Sym2 V) (h : f ∈ L) (x : V) (hx : x ∈ chordCycleVerts U hU f) :
        x ∉ chordCycleVerts U hU e := fun h' =>
      he f h x h' x hx (treePath U hU root x).end_mem_support
    have hf' (f : Sym2 V) (h : f ∈ L) (y) :
        Measure.pi (fun x : Subtype (roughPathPin U hU root f) => μ x)
          (roughPinSection (roughPathPin U hU root f) y (test f)) ≤ c := by
      have eq : (fun x : Subtype (roughPathPin U hU root f) => μ x) = fun x => ν x.val := by
        funext x
        exact if_neg (fun hx : free x => outside f h x x.property.1 hx.1)
      rw [eq]
      exact hf f (List.mem_cons_of_mem _ h) y
    have keep (p q : V → RoughPin) (h : ∀ x, ¬ free x → p x = q x)
        (hp : p ∈ ⋂ f ∈ L, test f) : q ∈ ⋂ f ∈ L, test f := by
      have hpin x (hx : x ∉ chordCycleVerts U hU e) := h x (fun he => hx he.1)
      have hg x (hx : x ∉ chordCycleVerts U hU e) : (g p).force x = (g q).force x := by
        apply hlocal p q x (hpin x hx)
        intro y hy hyx
        apply h y
        rintro ⟨_,hy',hh⟩
        exact hx (hyx ▸ hh)
      refine mem_iInter₂.mpr fun f hL => htest f (List.mem_cons_of_mem _ hL) p q ?_
        (mem_iInter₂.mp hp f hL)
      intro x hx
      exact ⟨hpin x (outside f hL x hx),
        rough_short_retained_trajectory U hU root (g p) (g q) B h0 p q α (he f hL) hpin hg hx⟩
    have htail := ih hl (fun f h => hm f (List.mem_cons_of_mem _ h))
      (fun f h => htest f (List.mem_cons_of_mem _ h)) μ hμ hf'
    have hmeas : MeasurableSet (⋂ f ∈ L, test f) :=
      MeasurableSet.biInter (Set.to_countable {f | f ∈ L}) (fun f h => hm f (List.mem_cons_of_mem _ h))
    rw [show (⋂ f ∈ e::L, test f) = test e ∩ ⋂ f ∈ L, test f by
      ext p; simp]
    refine (rough_remove_block ν free (hm e (by simp)) hmeas keep c hc (hf e (by simp))).trans ?_
    rw [List.length_cons,pow_succ',mul_assoc]
    exact mul_le_mul' le_rfl htail

end CoulombR3.Section2
