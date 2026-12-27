import NewtonI.Energy.Initial
import NewtonI.Energy.Budget
import NewtonI.Energy.Replacement

/-! One Borel symmetric event for energy on the whole window. Both
conservation laws have the attractive sign. -/
open Set Function MeasureTheory Filter
open scoped Classical
open CoulombR3.Section1
namespace NewtonI.NewtonBackground
open Energy Concentration Particles
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
variable (B : NewtonBackground) {n : ℕ} {x : State n} {η t : ℝ}

def energyGood (n : ℕ) (η : ℝ) := B.kinGood n η ∩ B.potentialGood n η
def extraCost := B.kinCost + B.kernelC
def enConstant := 3*(B.speedBound+3)+1+|B.pot 0|
def energyError (t : ℝ) (x : State n) :=
  |kinetic (evolve t x) - B.kin t| + |potential (evolve t x) - B.pot t|

lemma extra_pos : 0 < B.extraCost := add_pos_of_nonneg_of_pos B.kinCost_nn B.kernelC_pos
lemma energy_meas (n : ℕ) (η : ℝ) : MeasurableSet (B.energyGood n η) :=
  (B.kinGood_meas n η).inter (B.potentialGood_meas n η)
lemma energy_symm (n : ℕ) (η : ℝ) : SymmetricEvent (B.energyGood n η) :=
  (B.kinGood_symm n η).inter (B.potentialGood_symm n η)
lemma energy_tail (hn : 0 < n) (hp : 0 < η) :
    (product B.seedLaw n).real (B.energyGood n η)ᶜ ≤ B.extraCost/n/η^2 := by
  rw [energyGood,compl_inter,extraCost,add_div,add_div]
  exact (measureReal_union_le _ _).trans (add_le_add (B.kinGood_tail hn hp) (B.potential_tail hn hp))

lemma support_vel {z} (h : B.f 0 z ≠ 0) : ‖z.2‖ ≤ B.C0 :=
  (le_add_of_nonneg_left (norm_nonneg _)).trans (B.hf_support _ B.start_time z h)

theorem kinetic_error (hn : 0 < n) (hg : x ∈ B.good hn (η^2))
    (he : x ∈ B.energyGood n η) (hv : ∀ i, B.f 0 (x i) ≠ 0)
    (hp : 0 < η) (hη : η ≤ 1) (ht : t ∈ Icc 0 B.T) :
    |kinetic (evolve t x)-B.kin t| ≤ (B.speedBound+3)*η := by
  apply (abs_sub_le _ (avg (B.halfSpeed t) x) _).trans
  have hh : |avg (B.halfSpeed t) x - B.kin t| ≤ 2*η := B.kinGood_uniform hp he.1 ht
  apply (add_le_add (B.replace_kinetic hn hg ht (fun i => B.support_vel (hv i)) hp hη) hh).trans_eq
  ring

theorem total_error (hn : 0 < n) (hg : x ∈ B.good hn (η^2))
    (he : x ∈ B.energyGood n η) (hv : ∀ i, B.f 0 (x i) ≠ 0)
    (hp : 0 < η) (hη : η ≤ 1) (hl : 1 ≤ (n:ℝ)*η) (ht : t ∈ Icc 0 B.T) :
    B.energyError t x ≤ B.enConstant*η := by
  obtain ⟨z,hz⟩ := hg.1
  have h₁ := B.kinetic_error hn hg he hv hp hη ht
  have h₂ := B.kinetic_error hn hg he hv hp hη B.start_time
  rw [hz.evolve_eq hn B.start_time,hz.initial] at h₂
  have h₃ := B.potential_error hn hl he.2
  have h₄ : kinetic (evolve t x) - potential (evolve t x) = kinetic x - potential x := by
    rw [hz.evolve_eq hn ht]
    exact hz.conservation ht
  have h₅ : potential (evolve t x)-B.pot t =
      (kinetic (evolve t x)-B.kin t) - (kinetic x-B.kin 0) + (potential x-B.pot 0) := by
    linarith only [h₄,B.conservation ht]
  rw [energyError,h₅,enConstant]
  apply (add_le_add h₁ ((abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃))).trans_eq
  ring

end
end NewtonI.NewtonBackground
