import NewtonI.Fan.Endpoint
import NewtonI.Fan.Family

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

abbrev tolerance (C : ℝ) := 2*(C+4)
def FitsEntry (C : ℝ) (x : Joint A) (e : Entry B A.n) :=
  (x.i ≠ x.j ↔ e.separate) ∧
  e.time ∈ x.R.P.J ∧ x.R.P.s-e.time ≤ Probe.gap A.n ∧
  ∀ t ∈ Icc 0 e.time, ‖x.left.path t-e.left t‖ ≤ tolerance C * fanInner A.n ∧
                        ‖x.right.path t-e.right t‖ ≤ tolerance C * fanInner A.n

def Available (u : ℝ) (flag : Bool) (x : Joint A) :=
  Point.Window beta0 u x.R ∧ x.R.room ∧ (x.i ≠ x.j ↔ flag = true)

lemma time_mem (hB : A.D.B = B.toNewtonBackground) (hu : u ∈ A.I) :
    u ∈ Icc 0 B.T := by
  change u ∈ Icc 0 A.D.B.T at hu
  rwa [hB] at hu

def record (hB : A.D.B = B.toNewtonBackground) (x : Joint A) {flag : Bool}
    (h : Available u flag x) : Entry B A.n where
  time := u
  htime := time_mem hB (x.R.P.full h.1.2.2.2.2)
  left := x.R.boundary x.i u
  right := x.R.boundary x.j u
  separate := x.i ≠ x.j
  hl := x.R.endpoint h.1.1 h.1.2.1 h.2.1 _ h.1.2.2.2.2
  hr := x.R.endpoint h.1.1 h.1.2.1 h.2.1 _ h.1.2.2.2.2
  close := by
    intro hn lam hl
    apply le_trans _ (x.R.near_bound h.1.1 h.1.2.1 hn h.1.2.2.2.2
      ((Real.rpow_pos_of_pos x.R.nn _).trans_le hl.1))
    unfold BTest
    apply le_of_eq
    congr 1
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [BIntegrand,Trial.boundary,fanClamp_eq ht,Prefix.X]

lemma fits {x y : Joint A} {flag : Bool} (hB : A.D.B = B.toNewtonBackground)
    (hx : Available u flag x) (hy : Available u flag y)
    (hr : x.R.P.s-u ≤ Probe.gap A.n)
    (h : Joint.close u (2*((C+4)*Point.tolerance A.n beta0)) x y) :
    FitsEntry C x (record hB y hy) := by
  refine ⟨hx.2.2.trans hy.2.2.symm,hx.1.2.2.2.2,hr,?_⟩
  intro t ht
  change t ∈ Icc 0 u at ht
  have h₁ : 2*((C+4)*Point.tolerance A.n beta0) = tolerance C * fanInner A.n := by
    unfold tolerance Point.tolerance beta0 fanInner
    rw [mul_assoc,show 4*(gamma0/2)=2*gamma0 by ring]
  change ‖x.left.path t - y.R.boundary y.i u t‖ ≤ _ ∧ ‖x.right.path t - y.R.boundary y.j u t‖ ≤ _
  simp only [Trial.boundary,fanClamp_eq ht,← h₁]
  exact ⟨h.1 _ ht,h.2 _ ht⟩

end
end NewtonI.Fan
