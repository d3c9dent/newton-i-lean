import CoulombR3.Section3.PinsSum
import CoulombR3.Section3.PinsWindows
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 1200000

variable {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ}
local notation "C" => ConnStampedSubgraph G (Fin m)


variable {T N B c : ℝ}
  {μ : Sym2 V → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]
  {E : Sym2 V → Set ℝ}

def retainedCost (F : Finset (Sym2 V)) (a : ℕ → ℝ) (M : ℝ)
    (w : Sym2 V → ℝ) (H : G.Subgraph) := 40^H.edgeSet.ncard * outerWeight F a M w H

def Coverage (μ : Sym2 V → Measure ℝ) (E : Sym2 V → Set ℝ)
    (T : ℝ) (hn : 3 ≤ N) (B : ℝ) (Z : ℝ) (M : ℝ)
    (w : Sym2 V → ℝ) (F : Finset (Sym2 V)) (a : ℕ → ℝ)
    (P : ConnStampedSubgraph G (Fin (blockCount N)) → Prop) : Prop :=
  ∀ (M₀ : ℕ) (Q : G.Subgraph → Sym2 V → Set ℝ),
    (∀ H ∈ underlying P, Windows H μ T N M₀ E (Q H)) →
    Z/2 ≤ ∑ H ∈ underlying P, retainedCost F a M w H *
      (timeProduct μ H).real (admissible H T hn B M₀ E (Q H))

lemma bins_meas (ht : 0 < T) (hn : 3 ≤ N) (e : Sym2 V) (l : Fin (blockCount N)) :
    MeasurableSet {t | bins V T hn e t = l} :=
  (bin_law ht hn).1 (measurableSet_singleton l)

theorem coverage {M : ℝ} (ht : 0 < T) (hn : 3 ≤ N)
    (hb : 0 < B) (hc : 0 < c) (hc' : c ≤ 1)
    (F : Finset (Sym2 V)) (A : G.Subgraph) (R : ℕ) (a : ℕ → ℝ) (ha : ∀ g, 0 ≤ a g)
    (w : Sym2 V → ℝ)
    (me : ∀ e, MeasurableSet (E e)) (pos : ∀ e ∈ G.edgeSet, 0 < (μ e).real univ)
    (rare : ∀ e ∈ G.edgeSet, 120*(μ e).real (E e) ≤ (μ e).real univ)
    (limit : ∀ e ∈ G.edgeSet, ∀ u ∉ E e, u ≤ T)
    (P : ConnStampedSubgraph G (Fin (blockCount N)) → Prop)
    (sz : ∀ X, P X → graphSizeD c B (Real.log N) X.1 ≤ 100) :
    let W := weightP (G:=G) M c B (Real.log N) w (binMass G μ (bins V T hn))
    let Z := selectionZ F A R a W
    let Good := fun X => P X ∧ 0 < W X
    1/2 ≤ (∑ X, if P X then selectionMass F A R a W X * assigned29 μ (bins V T hn) E X else 0) →
    Coverage μ E T hn B Z M w F a Good := by
  intro W Z Good low M₀ Q q
  apply (sum_unstamped (μ:=μ) (M:=M) (B:=B) (c:=c) (log_pos_of_three_le hn).le
    F A R a ha w (bins_meas ht hn) me P low).trans
  apply Finset.sum_le_sum
  intro H m
  have h : 0 ≤ outerWeight F a M w H :=
    mul_nonneg (ha _) (capFactor_pos M w H).le
  unfold retainedCost
  rw [mul_comm (40^_),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h
  exact (q H m).pay ht hn hb hc hc' (P:=Good) (fun X hx => sz X hx.1) pos rare limit

end
end CoulombR3.Section3.Pins
