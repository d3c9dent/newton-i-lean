import NewtonI.Dressed.Regular
import NewtonI.Series.Pay

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

open Series
def firstSmall (C : ℝ) := C*((A.b^profilePower A)^2*R.repeatLimit) ≤ 1/4
structure DiagReady (P : Ranks) (c B α ξ C : ℝ) : Prop where
  stopped : R.Stopped
  high : P.ν = R.L.nu
  star : R.starStop P c B α ξ
  repeats : R.repeatSize
  cost : 0 ≤ C
  small : R.firstSmall C
  allowed : Admits c ξ (C * R.P.a.A₀)

variable {P : Ranks}
lemma charge (h : R.DiagReady P c B α ξ C) (hb : R.P.tiny e) (ha : e.Adj f) :
    ∃ D : Dress.Charge 0 R.P.s,
      D.f = (fun t => C * R.load e f t) ∧ D.m = C*R.P.a.A₀*Real.log R.N * R.G.w f := by
  obtain ⟨z,hz⟩ := R.load_moment h.stopped h.repeats hb ha
  refine ⟨⟨fun t => C * R.load e f t,C*R.P.a.A₀*Real.log R.N*R.G.w f,z,
    continuousOn_const.mul (R.load_cont hb _),fun _ ht => mul_nonneg h.cost (R.load_pos _ _ ht),
    ?_,?_,?_⟩,rfl,rfl⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg h.cost R.P.a.cost.le)
      (Real.log_nonneg R.one)) (R.G.ww _).le
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (R.load_mass hb ha) h.cost).trans_eq (by ring)
  simp_rw [mul_left_comm _ C,intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hz h.cost).trans h.small

abbrev Outside {n : ℕ} (i j : Fin n) := ↥(others i j)
lemma outside_ne {n : ℕ} {i j : Fin n} (x : Outside i j) : i ≠ x.val :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1.symm
def armEdge {n : ℕ} {i j : Fin n} (x : Outside i j) := Edge.make (outside_ne x)

lemma arm_adj (hi : e.touch i) (hj : e.touch j) (ne : i ≠ j) (x : Outside i j) :
    e.Adj (armEdge x) := by
  rw [Edge.ext hi hj ne]
  exact Edge.adjacent _ _ (Finset.mem_erase.mp x.2).1.symm

def side (C : ℝ) (e : Edge A.n) (i j : Fin A.n) (t : ℝ) :=
  ∑ x : Outside i j, C * R.load e (armEdge x) t

theorem side_paid (h : R.DiagReady P c B α ξ C) (hn : Sizes R.N c ξ)
    (hb : R.P.tiny e) (hi : e.touch i) (hj : e.touch j) (ne : i ≠ j) :
    Majorized R.P.s (rate R.N ξ) (headBound R.N ξ) (massBound R.N ξ) (R.side C e i j) := by
  have hh (x : Outside i j) := R.charge h hb (arm_adj hi hj ne x)
  choose D hf hm using hh
  have hs : Series.Star (R.w i) (others i j) R.N c ξ :=
    R.star_symmetric P h.high h.stopped h.star hb hi hj ne
  refine (hn.combine h.allowed (R.wn i) hs D ?_).mono ?_
  · intro x
    rw [hm,w,Mask.value _ (outside_ne x)]
    rfl
  intro t _
  exact Finset.sum_le_sum (fun x _ => (congrFun (hf x).symm t).le)

end
end NewtonI.Physical.Trial
