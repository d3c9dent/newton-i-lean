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

open Function
open scoped Nat NNReal Topology

structure Driver (a : ℝ) (A : ℝ → E →L[ℝ] E) (K : ℝ) : Prop where
  pos : 0 ≤ a
  nn : 0 ≤ K
  meas : StronglyMeasurable A
  bound : ∀ t ∈ Icc 0 a, ‖A t‖ ≤ K

namespace Driver

variable {A : ℝ → E →L[ℝ] E} {K : ℝ}

omit [CompleteSpace E] in
lemma forcing (h : Driver a A K) {u : ℝ → E} (hu : Continuous u) (ht : t ∈ Icc 0 a) :
    IntervalIntegrable (fun z => A z (u z)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have m : StronglyMeasurable (fun z => A z (u z)) :=
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      (h.meas.prodMk hu.stronglyMeasurable)
  have v := (continuous_const.mul hu.norm : Continuous (fun z => K * ‖u z‖)).integrableOn_Icc
    (μ:=volume) (a:=0) (b:=t)
  apply (v.mono_set Ioc_subset_Icc_self).mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact (A z).le_of_opNorm_le (h.bound z ⟨hz.1.le,hz.2.trans ht.2⟩) _

def liftCurve (h : Driver a A K) (f : C(Icc 0 a, E)) : ℝ → E :=
  fun t => f (projIcc 0 a h.pos t)

omit [CompleteSpace E] in
lemma cont (h : Driver a A K) (f : C(Icc 0 a, E)) : Continuous (h.liftCurve f) :=
  f.continuous.comp continuous_projIcc

def step (h : Driver a A K) (x : E) (f : C(Icc 0 a, E)) : C(Icc 0 a, E) where
  toFun t := x + ∫ u in (0:ℝ)..t.val, A u (h.liftCurve f u)
  continuous_toFun := by
    have i := h.forcing (h.cont f) (show a ∈ Icc 0 a from ⟨h.pos,le_rfl⟩)
    have c := intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
    exact continuous_const.add (continuousOn_iff_continuous_domRestrict.mp (c.mono Icc_subset_uIcc))

omit [CompleteSpace E] in
lemma iter (h : Driver a A K) (x : E) (f g : C(Icc 0 a,E)) (n : ℕ) (t : Icc 0 a) :
    dist ((h.step x)^[n] f t) ((h.step x)^[n] g t) ≤
      (K * t.val)^n / (n ! : ℝ) * dist f g := by
  have kn := h.nn
  induction n generalizing t with
  | zero =>
    simpa using ContinuousMap.dist_apply_le_dist (f:=f) (g:=g) t
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',dist_eq_norm]
    let F := (h.step x)^[n] f
    let G := (h.step x)^[n] g
    change ‖(x + ∫ u in (0:ℝ)..t.val, A u (h.liftCurve F u)) -
        (x + ∫ u in (0:ℝ)..t.val, A u (h.liftCurve G u))‖ ≤ _
    rw [add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
      (h.forcing (h.cont F) t.property) (h.forcing (h.cont G) t.property)]
    apply le_trans (b := ∫ u in (0:ℝ)..t.val, K^(n+1) * u^n / (n ! : ℝ) * dist f g)
    · apply intervalIntegral.norm_integral_le_of_norm_le t.property.1 _
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      filter_upwards with u hu
      have m : u ∈ Icc 0 a := ⟨hu.1.le,hu.2.trans t.property.2⟩
      rw [← map_sub]
      apply ((A u).le_of_opNorm_le (h.bound u m) _).trans
      rw [← dist_eq_norm]
      simp only [liftCurve,projIcc_of_mem h.pos m]
      apply (mul_le_mul_of_nonneg_left (ih ⟨u,m⟩) kn).trans
      dsimp only
      rw [mul_pow,pow_succ K]
      exact le_of_eq (by ring)
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul,integral_pow,Nat.factorial_succ,Nat.cast_mul,
      Nat.cast_succ,zero_pow (by omega : n+1 ≠ 0),sub_zero,mul_pow,div_mul_eq_div_div]
    exact le_of_eq (by ring)

omit [CompleteSpace E] in
lemma contracting (h : Driver a A K) (x : E) :
    ∃ (n : ℕ) (L : ℝ≥0), ContractingWith L (h.step x)^[n] := by
  obtain ⟨n, hn⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (K*a)).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  have kn := h.nn
  have ap := h.pos
  have u : 0 ≤ (K*a)^n/(n !:ℝ) := by positivity
  refine ⟨n,⟨_,u⟩,hn,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  rw [ContinuousMap.dist_le (by exact mul_nonneg u dist_nonneg)]
  intro t
  apply (h.iter x f g n t).trans
  have t0 := t.property.1
  change _ ≤ (K*a)^n/(n ! : ℝ) * dist f g
  gcongr
  exact t.property.2

theorem solve (h : Driver a A K) (x : E) :
    ∃ X : ℝ → E, X 0 = x ∧ Prim a X (fun u => A u (X u)) := by
  obtain ⟨n,L,c⟩ := h.contracting x
  obtain ⟨f,hf⟩ : ∃ f, IsFixedPt (h.step x) f :=
    ⟨_,c.isFixedPt_fixedPoint_iterate⟩
  have eq (t) (ht : t ∈ Icc 0 a) :
      h.liftCurve f t = x + ∫ u in (0:ℝ)..t, A u (h.liftCurve f u) := by
    unfold liftCurve
    rw [projIcc_of_mem h.pos ht]
    exact congrArg (fun g : C(Icc 0 a,E) => g ⟨t,ht⟩) hf.symm
  have z := eq 0 ⟨le_rfl,h.pos⟩
  simp only [intervalIntegral.integral_same,add_zero] at z
  refine ⟨_,z,h.forcing (h.cont f) ⟨h.pos,le_rfl⟩,?_⟩
  intro t ht
  rw [eq t ht,z,add_sub_cancel_left]

theorem fundamental (h : Driver a A K) :
    ∃ Φ : ℝ → E →L[ℝ] E, Φ 0 = ContinuousLinearMap.id ℝ E ∧
      Prim a Φ (fun u => (A u).comp (Φ u)) := by
  let C := ContinuousLinearMap.compL ℝ E E E
  have p : Driver a (fun t => C (A t)) K := by
    refine ⟨h.pos,h.nn,C.continuous.comp_stronglyMeasurable h.meas,?_⟩
    intro t ht
    apply (C.le_of_opNorm_le (ContinuousLinearMap.norm_compL_le ℝ E E E) _).trans
    rw [one_mul]
    exact h.bound t ht
  exact p.solve (ContinuousLinearMap.id ℝ E)

theorem unique (h : Driver a A K) (p : Prim a f (fun u => A u (f u)))
    (q : Prim a g (fun u => A u (g u))) (link : f 0 = g 0) : EqOn f g (Icc 0 a) := by
  have fixed {u : ℝ → E} (d : Prim a u (fun t => A t (u t))) (e : u 0 = g 0) :
      IsFixedPt (h.step (g 0)) (⟨_,continuousOn_iff_continuous_domRestrict.mp d.cont⟩ :
        C(Icc 0 a,E)) := by
    let U : C(Icc 0 a,E) := ⟨_,continuousOn_iff_continuous_domRestrict.mp d.cont⟩
    change h.step (g 0) U = U
    ext t
    change g 0 + (∫ s in (0:ℝ)..t.val, A s (h.liftCurve U s)) = u t
    rw [← e,← eq_sub_iff_add_eq',d.eq t t.property]
    apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
    intro s hs
    have m : s ∈ Icc 0 a := ⟨hs.1.le,hs.2.le.trans t.property.2⟩
    simp only [liftCurve,projIcc_of_mem h.pos m]
    rfl
  obtain ⟨n,L,c⟩ := h.contracting (g 0)
  have eq := c.fixedPoint_unique' ((fixed p link).iterate n) ((fixed q rfl).iterate n)
  intro t ht
  exact congrArg (fun v : C(Icc 0 a,E) => v ⟨t,ht⟩) eq

end Driver

lemma Prim.map {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (p : Prim a f F) (L : E →L[ℝ] H) :
    Prim a (fun t => L (f t)) (fun t => L (F t)) := by
  refine ⟨⟨L.integrable_comp p.int.1,L.integrable_comp p.int.2⟩,?_⟩
  intro t ht
  rw [L.intervalIntegral_comp_comm (p.subint ht),← p.eq t ht,map_sub]

end
end CoulombR3.Section3.Diagonal
