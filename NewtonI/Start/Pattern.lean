import NewtonI.Start.Tree
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Start
/- Adapted from CoulombR3/Section3/StartPattern.lean for the Newtonian initial density. -/
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}


def W (F : NewtonBackground) (N A : ℝ) (x : I → Pt) :=
  pairs (weight F N A) (weight_neg F N A) x
def high (F : NewtonBackground) (N A b : ℝ) (x : I → Pt) (i j : I) :=
  i ≠ j ∧ N^b ≤ W F N A x s(i,j)

lemma high_symm {b : ℝ} {x : I → Pt} {i j : I} (a : high F N A b x i j) :
    high F N A b x j i := ⟨a.1.symm,by rw [Sym2.eq_swap]; exact a.2⟩

def alert (F : NewtonBackground) (N A b : ℝ) (x : I → Pt) (i j : I) :=
  exceed F N A (level N b) (x i - x j)

lemma alert_one {b : ℝ} {x : I → Pt} {i j : I} (hn : 1 < N)
    (a : high F N A b x i j) : alert F N A b x i j = 1 := by
  exact ite_eq_left ((weight_iff hn F A b _).mp a.2)

def badKernel (F : NewtonBackground) (hn : 1 ≤ N) (hl : 1 ≤ Real.log N) (ha : 0 < A)
    {b : ℝ} (hb : -1 ≤ b) (bt : b ≤ 1) : Kernel F where
  f := exceed F N A (level N b)
  even z := by simp [exceed,energy_neg]
  meas := exceed_meas F N A _
  price := ENNReal.ofReal (chance F N A b)
  one := weight_probability F hn hl ha hb bt

def payKernel (F : NewtonBackground) (hn : 1 < N) (hl : 1 ≤ Real.log N) (ha : 0 < A) :
    Kernel F where
  f z := ENNReal.ofReal (boosted F N A z)
  even z := by rw [boosted_neg]
  meas := (boosted_meas F N A).ennreal_ofReal
  price := ENNReal.ofReal (boostFee F A / (N*Real.log N))
  one := boosted_law F hn hl ha

namespace Kernel
variable (g : Kernel F)
def val (i j : I) (x : I → Pt) := g.f (x i - x j)
lemma val_meas (i j : I) : Measurable (g.val i j) :=
  g.meas.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
lemma single {i j : I} (ij : i ≠ j) :
    (∫⁻ x, g.val i j x ∂iid F I) ≤ g.price := by
  simpa [val] using (g.leaf ij.symm (q:=fun _ => 1) measurable_const (by simp))

lemma wedge {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (∫⁻ x, g.val i k x * g.val i j x ∂iid F I) ≤ g.price^2 := by
  rw [sq]
  refine le_trans (g.leaf ik.symm (g.val_meas i j) ?_) (mul_le_mul_right (g.single ij) _)
  intro x a
  simp [val,update_of_ne ik,update_of_ne jk]

lemma triple {i j k d l : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (di : d ≠ i) (dj : d ≠ j) (dk : d ≠ k) (dl : d ≠ l) :
    (∫⁻ x, g.val l d x * (g.val i k x * g.val i j x) ∂iid F I) ≤ g.price^3 := by
  rw [pow_succ']
  refine le_trans (g.leaf dl (q:=fun x => g.val i k x * g.val i j x)
    ((g.val_meas _ _).mul (g.val_meas _ _)) ?_) (mul_le_mul_right (g.wedge ij ik jk) _)
  intro x a
  simp [val,update_of_ne di.symm,update_of_ne dj.symm,update_of_ne dk.symm]

lemma event_le {s : Set (I → Pt)} {f : (I → Pt) → ℝ≥0∞}
    (mf : Measurable f) (h : ∀ x ∈ s, f x = 1) :
    iid F I s ≤ ∫⁻ x, f x ∂iid F I := by
  have m : MeasurableSet {x | f x = 1} := measurableSet_eq_fun mf measurable_const
  refine (measure_mono (show s ⊆ {x | f x = 1} from h)).trans ?_
  rw [←lintegral_indicator_one m]
  apply lintegral_mono
  intro x
  by_cases a : f x = 1 <;> simp [a]
end Kernel

end
end NewtonI.Start
