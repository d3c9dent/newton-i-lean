import NewtonI.Stop.Calibrate
import NewtonI.Probe.Proposition

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin NewtonI.Tree
open Coarse.Single
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable (F : NewtonBackground)

def Probed (A : Cover.Family) (q : Settings) (C D : ℝ)
    {Ω : Type} [MeasurableSpace Ω] (S : NewtonSample A.D.B A.n Ω) (x₀ : Ω) :=
  (∀ R, Probe.Listed A.n q.γ R → Probe.Singles S q q.K R D) ∧
  ∀ z, Probe.Passes S q q.K (dyadicScaleList A.n q.γ z) C x₀

def OnSample (F : NewtonBackground) (bg : Physical.Background) {err : ℝ} (he : 0 < err)
    (C D : ℝ) (n : ℕ) :=
  let q := qChoice bg err he
  ∀ A : Cover.Family, Matches bg A n → A.D.B = F → A.b = q.b n →
  ∀ {Ω : Type} [MeasurableSpace Ω] (S : NewtonSample A.D.B A.n Ω),
    High S.P (Real.exp (-((n:ℝ)^q.γ))) (Probed A q C D S)

/-- Probe constants are fixed uniformly in the yet-unknown field allowance. -/
lemma probes (base : Physical.Background) (he : 0 < err) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ v : ℝ,
      ∀ᶠ n : ℕ in atTop, OnSample F (base.withCost v) he C D n := by
  let q₀ := qChoice base err he
  obtain ⟨C,D,p,t,h⟩ := Probe.proposition_test_uniform.{0} F base.M base.H base.hM q₀ q₀.K
  refine ⟨C,D,p,t,fun v => ?_⟩
  let q := qChoice (base.withCost v) err he
  have s : q.K = q₀.K := rfl
  have u : 30*q.κ < q.γ := kappa_gamma base he
  filter_upwards [h q s q.γ (Bulk.gamma_small q) u,Bulk.count_scales q,
    eventually_gt_atTop 1] with n e b g
  intro A m hf hb Ω _ S
  obtain ⟨single,full⟩ := e A m.1 hf m.2.2.2.1 m.2.2.1 hb S
  have k := full b (dyadicScaleList n q.γ) (dyadicScale_mem_scaleRange g q.hg.le)
  have hn := m.1
  subst n
  exact k.mono (fun x₀ w => ⟨single,w⟩)

structure Prices (F : NewtonBackground) (ch : FixedChoice bg err h₀)
    (Mp : ℕ) (C₀ a C D : ℝ) (n : ℕ) : Prop where
  nodes : Calibrated ch Mp C₀ a n
  bigB : 2 ≤ ch.B
  tube : TubeBudget bg err
  posC : 0 < C
  posD : 0 < D
  mask : Large (K0 bg err) bg.H bg.M (armPower ch.c) C D (C1choice bg)
  scale : Bulk.Size (qChoice bg err h₀) bg.L0 (armPower ch.c) n
  probes : OnSample F bg h₀ C D n

theorem setup (base : Physical.Background) (he : 0 < err)
    (Mp : ℕ) (hc : 2 ≤ C₀) (a : ℝ) :
    let η := totalError base err
    let hp := positive base he
    ∃ C D v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
      ∀ᶠ n : ℕ in atTop, Prices F ch Mp C₀ a C D n := by
  intro η hp
  obtain ⟨C,D,p,t,h⟩ := probes F base hp
  obtain ⟨v,ch,u,w,b,q⟩ := choose_cost base he Mp hc a C D
  have k : 202*kappa base η < beta base η / 4 := by
    linarith only [kappa_beta base hp,beta_pos base hp]
  refine ⟨C,D,v,ch,?_⟩
  filter_upwards [q,h v,Bulk.size_eventual (qChoice (base.withCost v) η hp)
    base.hL0.le (armPower ch.c) k] with n e z s
  exact ⟨e,w,b,p,t,u,s,z⟩

end
end NewtonI.Stop

