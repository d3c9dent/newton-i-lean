import NewtonI.Physical.Signal

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles
open scoped Classical
set_option maxRecDepth 3200

namespace Prefix
variable {A : Cover.Family} (P : Prefix A) {t : ℝ} {i j k : Fin A.n}

open Binary Tube

abbrev two (i j : Fin A.n) (t : ℝ) := select i j (P.z t)
def errors (i j : Fin A.n) (t : ℝ) : Fin 2 → R3 := ![P.prim i j t,P.prim j i t]
abbrev actual (i j : Fin A.n) := physical A.S (P.two i j) (P.errors i j)
abbrev ref (i j : Fin A.n) := A.arc (select i j P.x)

def Controlled (i j : Fin A.n) (e : ℝ) :=
  ∀ t ∈ P.J, ‖P.prim i j t‖ ≤ e ∧ ‖P.prim j i t‖ ≤ e

variable {e : ℝ}

lemma dprim (i j : Fin A.n) (ht : t ∈ P.J) :
    HasDerivWithinAt (fun u => P.V i u-P.prim i j u)
      ((A.n:ℝ)⁻¹ • gravity (P.y i j t)+P.E i t) P.J t := by
  have he (u : ℝ) : P.V i u-P.prim i j u = P.U i j u := sub_sub_cancel _ _
  simp_rw [he]
  refine (P.dU i j ht).congr_deriv ?_
  rw [force,pairForce,y,gravity,neg_smul,smul_neg]

theorem members (hc : P.Controlled i j e) :
    Members A.D A.n (P.two i j) (P.errors i j) 0 P.s e := by
  refine ⟨A.D.zero,⟨P.origin,P.duration⟩,?_,?_,?_,?_,?_⟩
  · intro l
    fin_cases l <;> exact P.prim_zero _ _
  · rw [uIcc_of_le P.origin]
    intro l
    fin_cases l
    · exact P.cprim i j
    · exact P.cprim j i
  · rw [uIcc_of_le P.origin]
    intro u hu l
    fin_cases l
    · exact (hc u hu).1
    · exact (hc u hu).2
  · rw [uIcc_of_le P.origin]
    intro u hu l
    fin_cases l
    · exact (P.regular.dx hu i).hasDerivWithinAt
    · exact (P.regular.dx hu j).hasDerivWithinAt
  · rw [uIcc_of_le P.origin]
    intro u hu l
    fin_cases l
    · exact P.dprim i j hu
    · exact P.dprim j i hu

lemma actual_zero (i j : Fin A.n) : (P.actual i j).gap (P.ref i j) 0 = 0 := by
  have hr : (P.actual i j).rel 0 = (P.ref i j).rel 0 := by
    rw [ref,A.rel_zero]
    change relative A.S (select i j (P.z 0)) = _
    rw [P.regular.initial]
  have hc : (P.actual i j).cen 0 = (P.ref i j).cen 0 := by
    rw [ref,A.cen_zero]
    change centre (select i j (P.z 0)) = _
    rw [P.regular.initial]
  rw [History.gap,History.state,History.state,hr,hc,sub_self,norm_zero]

theorem tracking (hv : select i j P.x ∈ A.valid) (hc : P.Controlled i j e)
    (he : e/A.S ≤ A.δ) (ht : t ∈ P.J) :
    (P.actual i j).gap (P.ref i j) t ≤ A.b^A.p*(e/A.S) := by
  have h₀ : (P.actual i j).gap (P.ref i j) 0 + e/A.S ≤ A.δ := by
    rwa [P.actual_zero,zero_add]
  have h : (P.actual i j).gap (P.ref i j) t ≤
      A.b^A.p*((P.actual i j).gap (P.ref i j) 0 + e/A.S) :=
    A.tube hv (P.members hc) h₀ t (by rwa [uIcc_of_le P.origin])
  rwa [P.actual_zero,zero_add] at h

end Prefix

end
end NewtonI.Physical
