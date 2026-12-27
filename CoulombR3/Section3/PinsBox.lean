import CoulombR3.Section3.PinsResample
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)


def along (H : G.Subgraph) (μ : Sym2 V → Measure ℝ) (e : Sym2 V) :=
  if e ∈ H.edgeSet then μ e else Measure.dirac 0

instance along_finite (H : G.Subgraph) (μ : Sym2 V → Measure ℝ)
    [∀ e, IsFiniteMeasure (μ e)] (e : Sym2 V) : IsFiniteMeasure (along H μ e) := by
  unfold along
  split <;> infer_instance

def timeProduct (μ : Sym2 V → Measure ℝ) (H : G.Subgraph) := Measure.pi (along H μ)

instance time_finite (H : G.Subgraph) (μ : Sym2 V → Measure ℝ)
    [∀ e, IsFiniteMeasure (μ e)] : IsFiniteMeasure (timeProduct μ H) := by
  unfold timeProduct
  infer_instance

def old (κ : Sym2 V → ℝ → Fin m) (E : Sym2 V → Set ℝ) (X : C) (e : Sym2 V) : Set ℝ :=
  if X.1.stamp e = none then univ else {t | X.1.stamp e = some (κ e t)} ∩ (E e)ᶜ

def box (κ : Sym2 V → ℝ → Fin m) (E : Sym2 V → Set ℝ) (X : C) :=
  Set.pi univ (old κ E X)

variable {κ : Sym2 V → ℝ → Fin m} {E : Sym2 V → Set ℝ}
  {μ : Sym2 V → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

omit [Fintype V] in
lemma old_spec {X : C} {e : Sym2 V} {l : Fin m} {t : ℝ}
    (h : X.1.stamp e = some l) :
    t ∈ old κ E X e ↔ κ e t = l ∧ t ∉ E e := by simp [old,h,eq_comm]

lemma box_meas (mk : ∀ e l, MeasurableSet {t | κ e t = l})
    (me : ∀ e, MeasurableSet (E e)) (X : C) : MeasurableSet (box κ E X) := by
  apply MeasurableSet.pi countable_univ
  intro e _
  cases h : X.1.stamp e with
  | none => simp [old,h]
  | some l =>
    rw [show old κ E X e = {t | κ e t = l} ∩ (E e)ᶜ by ext; simp [old_spec h] ]
    exact (mk e l).inter (me e).compl

omit [Fintype V] in
lemma stamp_of_box {X : C} {t : Sym2 V → ℝ} (h : t ∈ box κ E X)
    (e : Sym2 V) (he : e ∈ X.1.sub.edgeSet) :
    X.1.stamp e = some (κ e (t e)) ∧ t e ∉ E e := by
  obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp ((X.1.stamp_support e).mpr he)
  have q := (old_spec hl).mp (h e (mem_univ e))
  exact ⟨by rw [q.1,hl],q.2⟩

omit [Fintype V] in
lemma distinguish {X Y : C} (h : X.1.sub = Y.1.sub) (n : X ≠ Y) :
    Disjoint (box κ E X) (box κ E Y) := by
  apply Set.disjoint_left.mpr
  intro t x y
  apply n
  refine Subtype.ext (StampedSubgraph.ext h ?_)
  funext e
  by_cases z : e ∈ X.1.sub.edgeSet
  · exact (stamp_of_box x e z).1.trans (stamp_of_box y e (h ▸ z)).1.symm
  rw [X.1.stamp_eq_none_of_not_mem z,Y.1.stamp_eq_none_of_not_mem (by rwa [← h])]

def binMass (G : SimpleGraph V) (μ : Sym2 V → Measure ℝ) (κ : Sym2 V → ℝ → Fin m)
    (e : Sym2 V) (l : Fin m) :=
  if e ∈ G.edgeSet then (μ e).real {t | κ e t = l} else if κ e 0 = l then (1:ℝ) else 0

lemma box_eq (mk : ∀ e l, MeasurableSet {t | κ e t = l})
    (E : Sym2 V → Set ℝ) (X : C) :
    edgeWeightProd (binMass G μ κ) X.1 * assigned29 μ κ E X =
      (timeProduct μ X.1.sub).real (box κ E X) := by
  let law := fun e => timeLaw29 (μ e) {t | X.1.stamp e = some (κ e t)}
  let allow := fun e => if X.1.stamp e = none then (univ : Set ℝ) else (E e)ᶜ
  change edgeWeightProd (binMass G μ κ) X.1 * (Measure.pi law).real (univ.pi allow) = _
  rw [edgeWeightProd,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,timeProduct,
    measureReal_def,box,Measure.pi_pi,ENNReal.toReal_prod]
  have missing (e) (_ : e ∈ Finset.univ) (he : e ∉ edgeFinset X.1) :
      (match X.1.stamp e with
       | none => (1:ℝ)
       | some l => binMass G μ κ e l) = 1 := by
    rw [X.1.stamp_eq_none_of_not_mem (by simpa using he)]
  erw [Finset.prod_subset (Finset.subset_univ _) missing,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases m : e ∈ X.1.sub.edgeSet
  · obtain ⟨l,hl⟩ := Option.ne_none_iff_exists'.mp ((X.1.stamp_support e).mpr m)
    have g := X.1.sub.edgeSet_subset m
    have q := congrArg ENNReal.toReal (times_cond (μ e) (mk e l) (E e)ᶜ)
    rw [ENNReal.toReal_mul] at q
    simpa [binMass,g,law,allow,along,m,old,hl,measureReal_def,eq_comm] using q
  have z := X.1.stamp_eq_none_of_not_mem m
  simp [z,law,allow,old,m,along]

end
end CoulombR3.Section3.Pins
