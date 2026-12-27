import NewtonI.Anchor.Allot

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
def InitMode (P : Trial A) (bg : Background) (e : Edge A.n) (s : ℝ) (x : Pair) (slowMode : Bool) :=
  if slowMode then s=0 ∧ P.G.fuse P.L e else
    ¬ P.G.fuse P.L e ∧ |s-P.G.τ e| ≤ slack bg A * P.G.h e ∧ sep x = sep (recorded P e s)

lemma Only.encounter (u : Only P J e) (m : Halt P bg J) (a : Stable bg P)
    (p : P.passing e) (w : Mild P e fixed) :
    Encounter A.D.B P.N (radius P.N (depth P) fixed) (depth P) (primary P.N)
      (P.arc a.stop p) (recorded P e) where
  pn := P.nn
  pr := a.positive _
  pe := Real.rpow_nonneg P.nn.le _
  safe := a.passing w p
  high := a.funds.low
  theta := by rw [P.arc_theta];exact P.penetration a.stop p
  mass := rfl
  rad _ _ := rfl
  true := u.truth m a

lemma Only.compare (u : Only P J e) (m : Halt P bg J) (a : Stable bg P)
    (w : Mild P e fixed) (mode : InitMode P bg e s x slowMode) (hs : s ∈ P.P.J)
    (b : ‖x-recorded P e s‖ ≤ primary P.N) :
    ∀ t ∈ P.P.J,
      ‖run A.D.B P.N (radius P.N (depth P) fixed) s x t-recorded P e t‖ ≤
        due bg A.b P.N slowMode ∧
      radius P.N (depth P) fixed ≤ ‖sep (run A.D.B P.N (radius P.N (depth P) fixed) s x t)‖ := by
  have z : 0 ≤ primary P.N := Real.rpow_nonneg P.nn.le _
  unfold InitMode at mode
  cases slowMode
  · rw [if_neg (by decide : ¬false=true)] at mode
    obtain ⟨h,r,k⟩ := mode
    have p : P.passing e := ⟨u.iso a.stop,fun q => h (P.binary_fuse q)⟩
    have g : (P.arc a.stop p).h = P.G.h e := by
      change (P.arc a.stop p).p / (P.arc a.stop p).Q = P.G.p e / P.G.Q e
      rw [P.arc_p a.stop p,P.arc_Q]
    have y := (u.encounter m a p w).ordinary hs b k a.funds.small
      (by rw [g,P.arc_tau]; exact r) (by rw [P.arc_Q];exact a.ordinary_fits e)
    intro t ht
    obtain ⟨j,l⟩ := y t ht
    refine ⟨j.trans ?_,l⟩
    rw [due,extra,if_neg (by decide : ¬false=true),mul_one]
    exact mul_le_mul_of_nonneg_right a.ordinary_fee z
  rw [if_pos rfl] at mode
  obtain ⟨rfl,h⟩ := mode
  intro t ht
  by_cases v : P.P.tiny e
  · have g := u.controlled m a
    have f : P.P.Controlled e.l e.r (primary P.N) := fun v hv =>
      ⟨(g _ hv).1.trans (half_le_self z),(g _ hv).2.trans (half_le_self z)⟩
    obtain ⟨j,l⟩ := tiny_pair (a.positive fixed) (P.P.valid P.init v) b a.seed (a.tiny fixed) f t ht
    exact ⟨j.trans (mul_le_mul_of_nonneg_right a.binary_fee z),l⟩
  let p : P.passing e := ⟨u.iso a.stop,v⟩
  obtain ⟨j,l⟩ := (u.encounter m a p w).distinguished hs b (a.slow_fits p h) t ht
  exact ⟨j.trans (mul_le_mul_of_nonneg_right (a.slow_fee p h) z),l⟩

end
end NewtonI.Anchor
