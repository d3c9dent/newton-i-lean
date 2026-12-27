import NewtonI.Count.Ranks
import NewtonI.Single.Rates
import CoulombR3.Section3.CountRule

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Count
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting Reduction NewtonI.Physical
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 2500
variable {V I : Type} [Fintype V] [Fintype I] {D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → PhasePoint} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V} {err : ℝ}

open Physical.Trial Fan Pair Weights Particles Physical.Prefix Occupation Net
open Coarse.Single
universe v
variable (bg : Physical.Background)

lemma small_tube (h : TubeBudget bg err) :
    kappa bg err * bg.pTube ≤ beta0 := by
  have p := lamStar_beta bg
  unfold lamStar at p
  exact h.trans (by linarith [nu_small bg,d2_lt_two_nu bg,bpos])

/-- The very same fan bound that was used before choosing K*, and hence G,R. -/
theorem p_fan (B₀ : NewtonExtended) (hL : B₀.L0 = bg.L0) (hE : B₀.Emax = bg.E)
    (he : 0 < err) (tube : TubeBudget bg err) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Cover.Family, Matches bg A n → A.D.B = B₀.toNewtonBackground →
      A.b = (qChoice bg err he).b n →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (S : NewtonSample B₀.toNewtonBackground A.n Ω),
        High S.P ((n:ℝ)^(-(2:ℝ))) (Works A S (qChoice bg err he) (fanM bg)) := by
  let q := qChoice bg err he
  have h : Net.Uniform (bulkK0 beta0) B₀.L0 bg.M B₀.Emax (fanCost bg) := by
    rw [hL,hE]
    exact fanCost_ok bg
  have hp : 0 < bg.pTube := lt_of_lt_of_le (by decide : 0 < 100) bg.pTube_ge
  have hf : q.Fits bg.p bg.pTube := settings_fits bg he (C1choice_pos bg)
  have hl : q.test.lamStar < beta0/10 := lamStar_beta bg
  have hk : q.κ * bg.pTube ≤ beta0 := small_tube bg tube
  filter_upwards [Point.size_eventual q hp bpos hk (bsmall.trans (by norm_num)) bg.H bg.M,
    trace_eventual q bg.H bg.M B₀.Emax hf,room_eventual q.K bg.M B₀.Emax,
    resolves_eventual B₀.L0 h.large,expected_eventual.{v} B₀] with n a ht hr hs hx
  intro U hm hB hb Ω _ S
  have hn := hm.1
  have hM := hm.2.2.2.1
  have hH := hm.2.2.1
  have hP := matches_tube hm
  change U.b = q.b n at hb
  subst n
  rw [← hb,← hP,← hM,← hH] at a
  rw [← hM,← hH] at ht
  rw [← hM] at hr h
  exact apply_table hB h a (by linarith [bpos]) ht hr hs hx S

end
end NewtonI.Count
