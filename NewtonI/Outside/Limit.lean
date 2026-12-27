import NewtonI.Outside.Flow

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

namespace Network
variable (A : Network V)

lemma step_sol (mk : ∀ e, Measurable (k e)) (e : Sym2 V) (j : V) (t : ℝ) :
    oneStep k (A.sol k) e j t = ⨆ d, oneStep k (A.iter k d) e j t := by
  simp only [oneStep,sol,ENNReal.mul_iSup]
  exact lintegral_iSup (fun d =>
    (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul
      ((mk e).mul (A.it_meas mk d j)))
    (fun _ _ h u => mul_le_mul_right (mul_le_mul_right (A.inc k h j u) _) _)

lemma eq_sol (mk : ∀ e, Measurable (k e)) (hi : i ∉ A.measured) (t : ℝ) :
    A.sol k i t = A.advance k (A.sol k) i t := by
  have hh (e : Sym2 V) :
      (∑ j ∈ A.next i e, oneStep k (A.sol k) e j t) =
      ⨆ d, ∑ j ∈ A.next i e, oneStep k (A.iter k d) e j t := by
    simp only [A.step_sol mk]
    exact ENNReal.finsetSum_iSup_of_monotone
      (f:=fun j d => oneStep k (A.iter k d) e j t)
      (fun j _ _ h => step_mono k (A.inc k h) e j t)
  have he : (∑ e, ∑ j ∈ A.next i e, oneStep k (A.sol k) e j t) =
      ⨆ d, ∑ e, ∑ j ∈ A.next i e, oneStep k (A.iter k d) e j t := by
    simp only [hh]
    exact ENNReal.finsetSum_iSup_of_monotone
      (f:=fun e d => ∑ j ∈ A.next i e, oneStep k (A.iter k d) e j t)
      (fun e _ _ h => Finset.sum_le_sum fun j _ => step_mono k (A.inc k h) e j t)
  rw [advance,he,ENNReal.mul_iSup]
  have h (d : ℕ) : A.iter k (d+1) i t = A.advance k (A.iter k d) i t := by simp [iter,hi]
  change A.sol k i t = ⨆ d, A.advance k (A.iter k d) i t
  simp_rw [← h]
  exact le_antisymm (iSup_le fun d => le_iSup_of_le d (A.inc k (Nat.le_succ d) i t))
    (iSup_le fun d => le_iSup (fun n => A.iter k n i t) (d+1))

lemma reflux_sol (mk : ∀ e, Measurable (k e)) (s : ℝ) :
    A.reflux k (A.sol k) s = ⨆ d, A.reflux k (A.iter k d) s := by
  let g (e : Sym2 V) j d := ∫⁻ t in Icc (0:ℝ) s, k e t * A.iter k d j t
  have hm (e j) : Monotone (g e j) :=
    fun _ _ h => lintegral_mono fun t => mul_le_mul_right (A.inc k h j t) _
  have hg (e j) : (∫⁻ t in Icc (0:ℝ) s, k e t * A.sol k j t) = ⨆ d, g e j d := by
    simp only [sol,ENNReal.mul_iSup]
    exact lintegral_iSup (fun d => (mk _).mul (A.it_meas mk d _))
      (fun _ _ h t => mul_le_mul_right (A.inc k h j t) _)
  simp only [reflux,hg,ENNReal.finsetSum_iSup_of_monotone (hm _)]
  exact ENNReal.finsetSum_iSup_of_monotone
    (f:=fun e d => ∑ j ∈ A.returning e, g e j d) (fun e _ _ h =>
      Finset.sum_le_sum fun j _ => hm e j h)

end Network

end
end NewtonI.Outside
