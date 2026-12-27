import NewtonI.Statement.Density
import NewtonI.Pair.Physical
import CoulombR3.Section4.RatesSingle

/-! The uncut system past the observation time, and the unordered pair energy. -/
open Set Filter Function MeasureTheory
open scoped Classical ContDiff ENNReal Topology
namespace NewtonI.Statement
open CoulombR3.Section1 Particles Transport VP.Picard
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3200
variable {T t ε c C d : ℝ} {n k : ℕ}

/-- Equation (A). This includes a regular continuation to some S > T. -/
def motion (T : ℝ) (x : State n) : Prop :=
  ∃ S > T, ∃ z : ℝ → State n, z 0 = x ∧
    ∀ t ∈ Icc 0 S, evolve t x = z t ∧
      ∀ i : Fin n, (∀ j, i ≠ j → 0 < ‖(z t i).1 - (z t j).1‖) ∧
        HasDerivAt (fun s => (z s i).1) (z t i).2 t ∧
        HasDerivAt (fun s => (z s i).2)
          (-(1/(n:ℝ)) • ∑ j ∈ Finset.univ.erase i,
            coulombK ((z t i).1 - (z t j).1)) t

lemma acc_no_self (x : State n) (i : Fin n) :
    acc x i = -(1/(n:ℝ)) • ∑ j ∈ Finset.univ.erase i, coulombK ((x i).1 - (x j).1) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), sub_self, one_div, neg_smul]
  simp only [coulombK,smul_zero,sub_zero]
  rfl

lemma continues (hn : 0 < n) (x : State n) (h : ENNReal.ofReal T < lifetime x) :
    motion T x := by
  obtain ⟨⟨S,_,z,u⟩,q⟩ := lt_iSup_iff.mp h
  refine ⟨S,(ENNReal.ofReal_lt_ofReal_iff'.mp q).1,z,u.initial,?_⟩
  intro t ht
  refine ⟨u.evolve_eq hn ht, fun i => ⟨u.apart t ht i,u.dx ht i,?_⟩⟩
  rw [← acc_no_self]
  exact u.dv ht i

def kinN (x : State n) := (∑ i, ‖(x i).2‖^2) / (2*n)
def potN (x : State n) :=
  (∑ p : {p : Fin n × Fin n // p.1 < p.2}, ‖(x p.val.1).1 - (x p.val.2).1‖⁻¹) / (n:ℝ)^2

lemma kinetic_eq (x : State n) : kinetic x = kinN x := by
  rw [kinetic,kinN,← Finset.mul_sum]
  ring

lemma potential_eq (x : State n) : potential x = potN x := by
  let g (i j : Fin n) := ‖(x i).1-(x j).1‖⁻¹
  have e := CoulombR3.Section4.Rates.twice_pairs g (fun i j => by unfold g; rw [norm_sub_rev])
  have h (i : Fin n) : (∑ j ∈ Finset.univ.erase i, g i j) = ∑ j, g i j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),show g i i = 0 by simp [g],sub_zero]
  simp_rw [h] at e
  change (((n:ℝ)⁻¹ / 2) * ∑ i, ∑ j, g i j) / n =
    (∑ p : CoulombR3.Section4.Rates.Pair n, g p.val.1 p.val.2) / (n:ℝ)^2
  rw [e]
  ring

end
end NewtonI.Statement
