import CoulombR3.Section3.CoordinatesLast
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open PinMoment
variable {N X Y P η δ K J x y e p A C σ α ε w b : ℝ}

structure Room (X Y P η δ : ℝ) : Prop where
  pos : 0 ≤ P
  nn : 0 ≤ η
  small : X*η ≤ 1/2
  resp : 2*X*(1+P) ≤ Y
  loss : 6*X*(1+P)*η ≤ δ

lemma Room.use {V : Set (Fin n)} {L : Layout V} {ha : 0 ≤ a}
    {D : Path a (Op (State n))} {g : Force a V} (ro : Room X Y P η δ)
    (fit : L.Fits a) (old : L.Bound ha D X) (h : (L.matrix ha D).det ≠ 0)
    (acc : Accelerations g)
    (bill : ∀ r ∈ Icc (0:ℝ) 1, (L.matrix ha (stage D (boost g) r)).det ≠ 0 →
      ∀ Z : ℝ, L.Bound ha (stage D (boost g) r) Z → L.Cost ha (stage D (boost g) r) g P η Z) :
    (L.matrix ha (D+boost g)).det ≠ 0 ∧ L.Bound ha (D+boost g) Y ∧
    Real.exp (-δ)*|(L.matrix ha D).det| ≤ |(L.matrix ha (D+boost g)).det| := by
  obtain ⟨ok,b,d⟩ := Layout.insert fit old h acc ro.pos ro.nn ro.small bill 1 ⟨zero_le_one,le_rfl⟩
  have eq : stage D (boost g) 1 = D + boost g := by rw [stage,one_smul]
  rw [eq] at ok b d
  exact ⟨ok,b.mono ro.resp,(mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg ro.loss)) (abs_nonneg _)).trans d⟩

lemma Room.mono (z : Room X Y P η δ) {P' η' : ℝ} (x : 0 ≤ X)
    (p : 0 ≤ P') (ep : P' ≤ P) (h : 0 ≤ η') (eh : η' ≤ η) :
    Room X Y P' η' δ :=
  ⟨p,h,(mul_le_mul_of_nonneg_left eh x).trans z.small,(le_trans (by gcongr) z.resp),
    le_trans (by have := z.pos; gcongr) z.loss⟩

lemma power' (h : x < y) (k : 0 ≤ K) : ∀ᶠ N : ℝ in atTop, K*N^x ≤ N^y := by
  simpa using log_budget h k 0

lemma vanish (h : x < 0) (k : 0 ≤ K) (d : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, K*N^x ≤ δ := by
  filter_upwards [power' h (div_nonneg k d.le)] with N b
  rw [Real.rpow_zero,div_mul_eq_mul_div,div_le_iff₀ d,one_mul] at b
  exact b

theorem room (d : 0 < δ) (kp : 0 ≤ K) (jp : 0 ≤ J)
    (h : x + p < y) (l : x + p + e < 0) :
    ∀ᶠ N : ℝ in atTop, ∀ P η, 0 ≤ P → 0 ≤ η →
      1+P ≤ K*N^p → η ≤ J*N^e → Room (N^x) (N^y) P η δ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),power' h (show 0 ≤ 2*K by positivity),
    vanish l (show 0 ≤ 6*K*J by positivity) (lt_min d (show (0:ℝ) < 1 by norm_num))]
    with N nn u v
  intro P η po ep pp ee
  rw [Real.rpow_add nn] at u
  rw [Real.rpow_add nn,Real.rpow_add nn] at v
  have s : 6*N^x*(1+P)*η ≤ min δ 1 := by
    apply le_trans (b:=6*N^x*(K*N^p)*(J*N^e))
    · gcongr
    exact le_trans (le_of_eq (by ring)) v
  refine ⟨po,ep,?_,?_,(le_min_iff.mp s).1⟩
  · nlinarith only [(le_min_iff.mp s).2,show 0 ≤ N^x*P*η by positivity]
  exact (mul_le_mul_of_nonneg_left pp (by positivity : 0 ≤ 2*N^x)).trans
    (le_trans (le_of_eq (by ring)) u)

end
end CoulombR3.Section3.Coordinates
