import CoulombR3.Section3.StartPhysical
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

lemma omega_eq (ht : P.t₁ = 0) (hn : 1 < P.N) (hd : 0 < d) (ha : 0 < A)
    (reg : Regular F (snap P)) (e : LocalEdge P) (T : ℝ) :
    (e.omega T d A).real univ = W F P.N A (snap P) s(e.left,e.right) := by
  have l := Real.log_pos hn
  have n := P.hN
  rw [weight_eq reg,LocalEdge.omega,GroupSystem.pulseWeightMeasure,ht,
    Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  exact congrArg ((A * Real.log P.N)⁻¹ * ·) (zero_pulse _ _ _ (span_pos hd hn.le reg e) (by positivity))

lemma dStar_eq (ht : P.t₁ = 0) (hn : 1 < P.N) (hd : 0 < d) (ha : 0 < A)
    (reg : Regular F (snap P)) (e : LocalEdge P) :
    (e.dStar d).real univ =
      A*Real.log P.N * W F P.N A (snap P) s(e.left,e.right) * e.initialScale := by
  have n := P.hN
  have l := Real.log_pos hn
  have r := radius_pos reg e
  have q : 0 < P.qScale e.left e.right 0 :=
    (Real.rpow_pos_of_pos P.hN _).trans_le (q_min hn.le reg e)
  rw [LocalEdge.dStar,GroupSystem.pulseDStarMeasure,ht,zero_pulse _ _ _ (span_pos hd hn.le reg e)
    (by positivity),weight_eq reg,startWeight,LocalEdge.initialScale]
  field_simp

lemma localD_zero (ht : P.t₁ = 0) (e : LocalEdge P) (J : Set ℝ) : e.localD J = 0 := by
  have h : volume (J ∩ Icc (0:ℝ) 0) = 0 := measure_mono_null inter_subset_right (by simp)
  rw [LocalEdge.localD,GroupSystem.D_int,ht,Measure.restrict_eq_zero.mpr h]
  simp

lemma occupied (ht : P.t₁ = 0) (e : LocalEdge P) (j : ℕ) {μ : Measure ℝ}
    (hp : 0 < μ.real (e.scaleWindow j)) :
    e.initialScale ≤ LocalEdge.dyadicScale j ∧ μ.real (e.scaleWindow j) = μ.real univ := by
  have m (t : ℝ) : min P.t₁ (max t 0) = 0 := by rw [ht,min_eq_left (le_max_right _ _)]
  have h : (e.scaleWindow j).Nonempty := by
    by_contra! a
    simp [a] at hp
  obtain ⟨t,p,q⟩ := h
  rw [m] at p q
  have eq : e.scaleWindow j = univ := Set.eq_univ_of_forall fun x => by
    unfold LocalEdge.scaleWindow
    simp only [mem_ofPred_eq,m]
    exact ⟨p,q⟩
  exact ⟨q,by rw [eq]⟩

lemma adjacent_clash (hg : Good F P.N A b σ (snap P))
    (e f : LocalEdge P) (a : e.Adj f)
    (he : P.N^b ≤ W F P.N A (snap P) s(e.left,e.right))
    (hf : P.N^b ≤ W F P.N A (snap P) s(f.left,f.right)) : False := by
  have pe : high F P.N A b (snap P) e.left e.right := ⟨e.2.2.2,he⟩
  have pf : high F P.N A b (snap P) f.left f.right := ⟨f.2.2.2,hf⟩
  have ee : e.left < e.right := e.2.1
  have ff : f.left < f.right := f.2.1
  apply hg.1
  rcases a with ⟨n,h|h|h|h⟩
  · exact ⟨e.left,e.right,f.right,fun c => n (Subtype.ext (Prod.ext h c)),pe,h.symm ▸ pf⟩
  · exact ⟨e.left,e.right,f.left,by omega,pe,h.symm ▸ high_symm pf⟩
  · exact ⟨e.right,e.left,f.right,by omega,high_symm pe,h.symm ▸ pf⟩
  · exact ⟨e.right,e.left,f.left,fun c => n (Subtype.ext (Prod.ext c h)),high_symm pe,
      h.symm ▸ high_symm pf⟩

end
end CoulombR3.Section3.Start
