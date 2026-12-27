import NewtonI.Anchor.Compare

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval RealInnerProductSpace
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open NewtonI.Particles
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
variable {N M R T S s t u v a₀ ρ ρ₀ t₁ t₂ c₀ W d D C K Z : ℝ}
  {B : NewtonBackground} {z z' : PhasePoint}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁ : PhasePoint}
open Predict (potential core)
open Restoration TreeVolume TreeVolume.Kick PinMoment
variable {Z₁ Z₂ : ℝ → Pair} {Y₀ τ Δ : ℝ} {z₁ : R3}
open CoulombR3.Section3.Anchor (Response bootstrap)
open Moment Passage
variable {U : Arc} {E Y L : ℝ}
variable {Z₀ : ℝ → Pair}
open Physical Physical.Trial
variable {A : Cover.Family} {P : Trial A} {i j k : Fin A.n} {e : Edge A.n}
open NewtonI.Timing NewtonI.Coordinates NewtonI.Seed
open scoped Sym2
variable {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {J : Full A.n} {n : ℕ}
variable {fixed slowMode : Bool}
open Predict (depth slack)
def gear (b : ℝ) (fixed : Bool) : ℝ := if fixed then 1 else b
def shell (M L b : ℝ) (fixed : Bool) := 2*M + L + 2 + 28802 * gear b fixed

lemma gear_one (A : Cover.Family) (fixed : Bool) : 1 ≤ gear A.b fixed := by
  unfold gear;split
  · exact le_rfl
  exact A.b1
lemma shell_ge (A : Cover.Family) (fixed : Bool) :
    gear A.b fixed ≤ shell A.M A.D.B.Emax A.b fixed := by
  unfold shell
  linarith only [gear_one A fixed,A.D.B.hEmax,A.mass]

lemma Stable.impact (a : Stable bg P) (w : Mild P e fixed) (p : P.passing e) :
    P.P.I e.l e.r ≤ 28802*gear A.b fixed := by
  have b := Real.sqrt_nonneg (P.G.θ e)
  have q : P.G.Q e ≤ 1 := (P.arc_Q a.stop p).ge.trans (P.arc a.stop p).Q_one
  refine (P.incident_I a.stop p).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (P.G.QQ e).le).trans
    ((mul_le_of_le_one_left b q).trans ?_)
  unfold gear
  split
  next v =>
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(w v).trans (by
      rw [one_pow]
      exact Real.rpow_le_one_of_one_le_of_nonpos P.one (by norm_num [iota]))⟩
  exact P.depth_b a.stop p

lemma Only.impact (h : Only P J e) (a : Stable bg P) (w : Mild P e fixed) :
    P.P.I e.l e.r ≤ 28802*gear A.b fixed := by
  by_cases p : P.P.tiny e
  · refine (P.tracked a.stop p).2.1.trans (le_trans ?_
      (by linarith only [gear_one A fixed] : (1:ℝ) ≤ 28802*gear A.b fixed))
    rw [Cover.Family.S,A.scale,NewtonI.Pair.scale]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ A.bp.le ((wallet_mono bg A.b1).trans a.pay) 40)
      (Real.rpow_nonneg P.nn.le _)).trans ?_
    rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
    exact Real.rpow_le_one_of_one_le_of_nonpos P.one (by push_cast;linarith only [Coarse.nu_cost bg])
  exact a.impact w ⟨h.iso a.stop,p⟩

lemma primary_one (P : Trial A) : primary P.N ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos P.one (by norm_num [mu₁])
lemma primary_nn (P : Trial A) : 0 ≤ primary P.N := Real.rpow_nonneg P.nn.le _

lemma Stable.light (a : Stable bg P) (h : ∀ j, i ≠ j → P.w i j ≤ P.N^mu₁) (ht : t ∈ P.P.J) :
    ‖Restore.dev P i t‖ ≤ reserve P.N := by
  have g := (Speed.bounded_row mu₁ a.stop ht h).trans (a.narrow.row mu_gap.1.le)
  linarith only [g,a.room,norm_nonneg (Restore.dev P i t)]

lemma Only.walk (u : Only P J e) (m : Halt P bg J) (a : Stable bg P)
    (l : i ∈ J.verts) (g : ¬e.touch i) (ht : t ∈ P.P.J) :
    ‖Restore.dev P i t‖ ≤ reserve P.N := by
  apply a.light _ ht
  intro j d
  apply u.row m l d
  intro eq
  rw [key,Sym2.eq_iff] at eq
  exact g (eq.imp (fun k => k.1) (fun k => k.1))

end
end NewtonI.Anchor

