import CoulombR3.Section3.PinsPayment
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



variable {V : Type} [Fintype V] {G : SimpleGraph V} {N T : ℝ}

omit [Fintype V] in
theorem tracks_closed (H : G.Subgraph) (T C : ℝ) :
    IsClosed {t | Tracks H T t C} := by
  unfold Tracks
  simp only [ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  unfold pathVar
  exact continuous_finsetSum _ fun i _ => Continuous.abs (Continuous.sub
    ((continuous_apply _).sup continuous_const) ((continuous_apply _).sup continuous_const))

theorem accurate_meas (H : G.Subgraph) (ht : 0 < T) (hn : 3 ≤ N) (B : ℝ) (M : ℕ) :
    MeasurableSet {t | Accurate H T hn t B M} := by
  let F := fun y : Sym2 V → Fin (blockCount N) =>
    stampVariation (restamp H (fun e _ => y e) (fun _ => 0))
  have hF : Measurable F := measurable_of_countable _
  have g : Measurable (fun t : Sym2 V → ℝ => fun e => wordBin T hn (t e)) :=
    Measurable.of_eval fun e => (bin_law ht hn).1.comp (show Measurable (fun t : Sym2 V → ℝ => t e) from measurable_pi_apply e)
  exact (measurableSet_le (hF.comp g) (measurable_const (a:=variationCap B M))).inter
    (tracks_closed H T _).measurableSet

lemma admissible_meas (H : G.Subgraph) (ht : 0 < T) (hn : 3 ≤ N) (B : ℝ) (M : ℕ)
    {E Q : Sym2 V → Set ℝ} (me : ∀ e, MeasurableSet (E e))
    (mq : ∀ e ∈ H.edgeSet, MeasurableSet (Q e)) :
    MeasurableSet (admissible H T hn B M E Q) := by
  have h : MeasurableSet {t : Sym2 V → ℝ | ∀ e ∈ H.edgeSet, t e ∈ Q e ∧ t e ∉ E e} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun he => ?_
    exact (show Measurable (fun t : Sym2 V → ℝ => t e) from measurable_pi_apply e) ((mq e he).inter (me e).compl)
  exact h.inter (accurate_meas H ht hn B M)


end
end CoulombR3.Section3.Pins
