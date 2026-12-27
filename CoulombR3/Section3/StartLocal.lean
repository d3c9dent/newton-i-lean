import CoulombR3.Section3.StartTestCost
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Start
open Section1 Section2 SimpleGraph Counting
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : ExtendedBackground}


variable {b σ ζ T d : ℝ} {P : GroupSystem n} {p : LocalTestParams}

theorem local_clear (ht : P.t₁ = 0) (hn : 1 < P.N) (hd : 0 < d) (ha : 0 < A)
    (reg : Regular F (snap P)) (hg : Good F P.N A b p.sigma (snap P)) (hb : b ≤ p.sigma/2)
    (l : A*Real.log P.N ≤ P.N^(p.sigma/4)) (T : ℝ) : Clear P p T d A := by
  obtain ⟨s,u,v,ll,ls,aa,_⟩ := small_parameters p hb
  have om := fun e => omega_eq ht hn hd ha reg e T
  have np := P.hN
  constructor
  · intro e f a j h
    obtain ⟨q,eq⟩ := occupied ht e j ((Real.rpow_pos_of_pos np _).trans_le h)
    rw [eq,om] at h
    rw [om]
    apply lt_of_not_ge
    intro w
    exact adjacent_clash hg e f a ((Real.rpow_le_rpow_of_exponent_le hn.le ll).trans h)
      ((scale_price hn.le u s ((q_min hn.le reg e).trans q)).trans w)
  · intro e f a j t h
    obtain ⟨q,eq⟩ := occupied ht e j ((Real.rpow_pos_of_pos np _).trans_le h)
    rw [eq,dStar_eq ht hn hd ha reg] at h
    rw [om]
    have qp := (Real.rpow_pos_of_pos np _).trans_le (q_min hn.le reg e)
    have low := slow_price hn aa hb l (q.trans t) qp.le (W_nn hn.le ha F _ _) h
    apply lt_of_not_ge
    exact fun w => adjacent_clash hg e f a low
      ((scale_price hn.le u s ((q_min hn.le reg e).trans q)).trans w)
  · intro f
    rw [om]
    exact lt_of_not_ge fun h => hg.2.1 ⟨_,_,f.2.2.2,h⟩
  · intro e f a h
    rw [om] at h ⊢
    exact lt_of_not_ge fun w => adjacent_clash hg e f a
      ((scale_price hn.le v s (q_min hn.le reg e)).trans h)
      ((Real.rpow_le_rpow_of_exponent_le hn.le ls).trans w)
  · intro e J
    simpa [localD_zero ht] using Real.rpow_pos_of_pos P.hN (-10*p.chi)

theorem Clear.noStrict (h : Clear P p T d A) : NoStrictPhysicalLocalTests P p T d A where
  weight e f a j v := (h.weight e f a j v.le).le
  slow e f a j t v := (h.slow e f a j t v.le).le
  spread _ f _ v := ((h.spread f).not_gt v).elim
  deflection e f a v := (h.deflection e f a v.le).le
  interval e a b _ _ _ _ _ _ := (h.interval e (Icc a b)).le

end
end CoulombR3.Section3.Start
