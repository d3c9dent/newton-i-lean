import CoulombR3.Section3.DiagonalSplice
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b t : ℝ} {f g F G : ℝ → E}


variable {c d : ℝ → ℝ}

lemma Prim.smul_rule (p : Prim a c d) (q : Prim a g G) (ht : t ∈ Icc 0 a) :
    c t • g t - c 0 • g 0 = ∫ u in (0:ℝ)..t, (d u • g u + c u • G u) := by
  have sub : uIcc 0 t ⊆ Icc 0 a := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have I := ((p.subint ht).smul_continuousOn (q.cont.mono sub)).add
    ((q.subint ht).continuousOn_smul (p.cont.mono sub))
  rw [SeparatingDual.eq_iff_forall_dual_eq (R:=ℝ)]
  intro l
  have h : IntervalIntegrable (fun u => l (G u)) volume 0 t :=
    ⟨l.integrable_comp (q.subint ht).1,l.integrable_comp (q.subint ht).2⟩
  have k (u : ℝ) (hu : u ∈ Icc 0 t) :
      l (g u) - l (g 0) = ∫ z in (0:ℝ)..u, l (G z) := by
    have m := Icc_subset_Icc_right ht.2 hu
    rw [← map_sub,q.eq u m,l.intervalIntegral_comp_comm (q.subint m)]
  have e := integral_mul_add_mul_of_integral (g:=fun u => l (g u)) (f:=c) ht.1
    (p.subint ht) h (fun u hu => p.eq u (Icc_subset_Icc_right ht.2 hu)) k
  rw [← l.intervalIntegral_comp_comm I]
  simpa only [map_add,map_sub,map_smul,smul_eq_mul] using e

lemma signed_position (p : Prim a c d) (q : Prim a g G)
    (r : Prim a f (fun u => d u • g u)) (zero : c 0 = 0) (ht : t ∈ Icc 0 a) :
    f t = f 0 + c t • g 0 + ∫ u in Icc 0 t, (c t-c u) • G u := by
  have sub : uIcc 0 t ⊆ Icc 0 a := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have k := (q.subint ht).continuousOn_smul (p.cont.mono sub)
  have j := p.smul_rule q ht
  rw [zero,zero_smul,sub_zero,intervalIntegral.integral_add (r.subint ht) k,← r.eq t ht] at j
  have hint : IntervalIntegrable (fun u => c t • G u) volume 0 t := (q.subint ht).smul (c t)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  simp_rw [sub_smul]
  rw [intervalIntegral.integral_sub hint k,intervalIntegral.integral_smul,← q.eq t ht,smul_sub]
  rw [show (∫ u in (0:ℝ)..t, c u • G u) = c t • g t - (f t-f 0) by rw [j]; abel]
  abel

lemma Prim.gap (p : Prim a c d) (h : ∀ u, |d u| ≤ 1) (t : ℝ) (ht : t ∈ Icc 0 a)
    (u : ℝ) (hu : u ∈ Icc 0 t) : |c t-c u| ≤ t-u := by
  have m : u ∈ Icc 0 a := ⟨hu.1,hu.2.trans ht.2⟩
  rw [show c t-c u = (c t-c 0)-(c u-c 0) by ring,p.eq _ ht,p.eq _ m,
    intervalIntegral.integral_interval_sub_left (p.subint ht) (p.subint m)]
  simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr hu.2)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=t) (C:=1) (f:=d)
      (fun x _ => by simpa using h x))

abbrev Field (V E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Sym2 V → ℝ → E →L[ℝ] E

def acc (J : Family V) (M : Field V E) (X : ℝ → E) (t : ℝ) := ∑ e ∈ J, M e t (X t)

/-- A concatenation of signed, first-order physical transfers, in elapsed time. -/
structure Run (V E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Kernel V) (s : ℝ) (J : Family V) (a : ℝ) (x y : E × E) where
  slot : Sym2 V → Slot s
  M : Field V E
  X : ℝ → E
  W : ℝ → E
  c : ℝ → ℝ
  d : ℝ → ℝ
  pos : 0 ≤ a
  init : c 0 = 0
  speed : ∀ t, |d t| ≤ 1
  start : X 0 = x.1 ∧ W 0 = x.2
  finish : X a = y.1 ∧ W a = y.2
  dom : ∀ e ∈ J, ∀ t ∈ Icc 0 a, ‖M e t‖ₑ ≤ twice (pulled slot k) e t
  clock : Prim a c d
  position : Prim a X (fun t => d t • W t)
  velocity : Prim a W (acc J M X)

variable {s : ℝ} {J : Family V} {x y : E × E} {k : Kernel V}

omit [Fintype V] in
lemma Run.phase (p : Run V E k s J a x y) :
    PhaseEquation J a (twice (pulled p.slot k)) p.M p.c x.1 x.2 p.X p.W := by
  refine ⟨p.pos,p.init,p.clock.gap p.speed,p.dom,p.position.cont,p.velocity.cont,?_,?_⟩
  · intro t ht
    rw [← p.start.1,← p.start.2]
    exact signed_position p.clock p.velocity p.position p.init ht
  intro t ht
  rw [← p.start.2, integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht.1]
  exact (sub_eq_iff_eq_add'.mp (p.velocity.eq t ht))

end
end CoulombR3.Section3.Diagonal
