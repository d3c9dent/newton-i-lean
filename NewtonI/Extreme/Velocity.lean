import NewtonI.Extreme.Events

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Extreme
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
open NewtonI.Descent (Band bands depth speed Class price tile wheels tick)
open NewtonI.Run (Draw)
variable {r z Qm ρ ξ : ℝ} {e : Physical.Edge A.n}
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Descent (visit_outer visited union_price deep_cost banded)
variable {F : NewtonBackground} {v : Band}

variable {x : State n}

lemma full_domain (last : P.P.s = A.T) : P.P.x ∈ domain A.T := by
  rw [←last]; exact ⟨_,P.P.regular⟩

lemma inverse_bound (last : P.P.s = A.T) (u : ∀ e, impact P e ≤ z) :
    inverse A.T P.P.x ≤ z := by
  obtain ⟨i,j,h,t,r,b⟩ := minimum P.two A.D.B.hT.le (full_domain last)
  have ht : t ∈ P.P.J := by rwa [J,last]
  rw [P.P.regular.evolve_eq P.P.size ht] at b
  rw [inverse,← b]
  let e := Physical.Edge.make h
  have g : ‖diff (P.P.z t) i j‖ = P.P.r e.l e.r t := by
    rcases Physical.Edge.orientation h with q|q
    · rw [show e.l = i from q.1,show e.r = j from q.2]
    rw [show e.l = j from q.1,show e.r = i from q.2]
    exact norm_sub_rev _ _
  rw [g]
  exact (impact_mono P e ht).trans (u e)

lemma impact_le (last : P.P.s = A.T) (e : Physical.Edge A.n) : impact P e ≤ inverse A.T P.P.x := by
  have t : P.G.τ e ∈ P.P.J := P.G.nearest e
  have p : P.G.p e ∈ gaps A.T P.P.x := by
    refine ⟨e.l,e.r,e.ne,_,P.P.full t,?_⟩
    rw [P.P.regular.evolve_eq P.P.size t];rfl
  rw [impact_eq,← mul_inv]
  exact inv_sup P.two A.D.B.hT.le (full_domain last) p

lemma inverse_pos (last : P.P.s = A.T) : 0 < inverse A.T P.P.x :=
  inv_pos.mpr (mul_pos P.nn (pmin_pos P.two A.D.B.hT.le (full_domain last)))

/-- A nonexceptional label can use the uniform speed bound. In an exceptional
passage keep Q in the fall estimate. It cancels the denominator in θ. -/
theorem speed_from_radius (s : P.Stopped) (l : P.light) (last : P.P.s = A.T) :
    vmax A.T P.P.x ≤ P.Cvel + Real.sqrt (inverse A.T P.P.x) := by
  obtain ⟨i,t,ht,e⟩ := maximum P.P.size A.D.B.hT.le (full_domain last)
  have ht' : t ∈ P.P.J := by rwa [J,last]
  rw [← e,P.P.regular.evolve_eq P.P.size ht']
  rcases P.spike s l i with calm | ⟨f,h,d,_⟩
  · exact (calm _ ht').trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have a : Real.sqrt (P.G.θ f) * P.G.Q f = Real.sqrt (impact P f) := by
    rw [impact,Real.sqrt_mul (P.G.θ_pos _).le,Real.sqrt_sq (P.G.QQ f).le]
  refine (P.by_fall s d h ht').trans (add_le_add (sub_le_self _ (by norm_num))
    ((P.max_fall s d.1 ht').trans ?_))
  rw [a];exact Real.sqrt_le_sqrt (impact_le last f)

def factor (L : ℝ) := 3+2*L^2
lemma factor_pos (L : ℝ) : 0 < factor L := by unfold factor;positivity

lemma joint_bound (s : P.Stopped) (l : P.light) (last : P.P.s = A.T)
    (hz : 1 ≤ z) (u : ∀ e, impact P e ≤ z) :
    inverse A.T P.P.x + (vmax A.T P.P.x)^2 ≤ factor P.Cvel*z := by
  have w := inverse_bound last u
  have a := (speed_from_radius s l last).trans
    (add_le_add (le_refl _) (Real.sqrt_le_sqrt w))
  have h := pow_le_pow_left₀ (vmax_nn P.P.size A.D.B.hT.le (full_domain last)) a 2
  have r := Real.sq_sqrt (zero_le_one.trans hz)
  have g := le_mul_of_one_le_right (sq_nonneg P.Cvel) hz
  unfold factor
  nlinarith only [w,h,r,g,sq_nonneg (P.Cvel - Real.sqrt z)]


end
end NewtonI.Extreme

