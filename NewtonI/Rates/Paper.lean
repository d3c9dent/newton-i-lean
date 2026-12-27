import NewtonI.Rates.Trajectory

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Rates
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
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Run (Draw setting)
variable {x : State A.n} {d : Draw I ht hT ch Mp C₀ C D n}

def success (d : Draw I ht hT ch Mp C₀ C D n) : Set (State d.A.n) :=
  (toMeasurable (I.iid d.A.n) d.failures)ᶜ

lemma success_meas (d : Draw I ht hT ch Mp C₀ C D n) : MeasurableSet (success d) :=
  (measurableSet_toMeasurable _ _).compl

lemma active {y : State d.A.n} (v : y ∈ success d) :
    (d.X y).P.x = y ∧ Stop.Usable (d.X y) ch C₀ C ∧
    Stop.Safe (d.X y) ch C₀ ∧ (d.X y).P.s = d.A.T := by
  obtain ⟨e,h⟩ := d.success y (fun p => v (subset_toMeasurable _ _ p))
  exact ⟨d.chart.init y e,d.chart.prior y e,h⟩

structure Good (d : Draw I ht hT ch Mp C₀ C D n) (ε : ℝ) (y : State d.A.n) : Prop where
  lifetime : ENNReal.ofReal T < Particles.lifetime y
  through : y ∈ domain T
  init : (d.X y).P.x = y
  last : (d.X y).P.s = d.A.T
  safe : Stop.Safe (d.X y) ch C₀
  prior : Stop.Prior (d.X y) ch C₀
  usable : Stop.Usable (d.X y) ch C₀ C
  bounds : (d.X y).BulkBounds (Stop.armPower ch.c) C
  strong : mean (I.ref ht hT) y ≤ errorLevel ε d.A.n
  labels : ∀ hn : 0 < d.A.n, (I.ref ht hT).labelMean hn y ≤ mean (I.ref ht hT) y

lemma successful (ch : FixedChoice bg err h₀) (small : err ≤ ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : Draw I ht hT ch Mp C₀ C D n), ∀ y ∈ success d, Good d ε y := by
  filter_upwards [trajectory (C₀:=C₀) (C:=C) ch] with n a
  intro d y hy
  obtain ⟨e,u,s,r⟩ := active hy
  have o := (d.X y).P.size
  have t : d.A.T = T := congrArg NewtonBackground.T d.field
  have through : y ∈ domain T := by
    exact ⟨_,show Regular y T (d.X y).P.z from (by
      have p := (d.X y).P.regular
      rw [e,r,t] at p
      exact p)⟩
  have est := a d.size (d.chart.matched.imp_left (fun _ => d.size)) (d.X y) u r o
  rw [d.field,e] at est
  have m : y ∈ d.E := (d.success y (fun p => hy (subset_toMeasurable _ _ p))).1
  exact ⟨(lifetime_gt_iff o ht.le).mpr through,through,e,r,s,(d.chart.ends y m).prior,u,
    u.bulk,est.2.trans (Real.rpow_le_rpow_of_exponent_le (d.X y).one (add_le_add le_rfl small)),
    fun _ => est.1⟩

/-- Proposition rates. All data are selected before the particle number and
all coordinates are controlled on a common measurable set of the product law. -/
theorem p_rates (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) (he : 0 < ε) :
    let base := setting I ht hT 0
    let η := Stop.totalError base ε
    let hp := Stop.positive base he
    let Mp := seedLimit base
    let C₀ := Descent.threshold (I.ref ht hT) base (dg base η)
    ∃ C D v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ∃ d : Draw I ht hT ch Mp C₀ C D n,
        MeasurableSet (success d) ∧
        (I.iid d.A.n).real (success d)ᶜ ≤ polynomial L δ n ∧
        ∀ y ∈ success d, Good d ε y := by
  intro base η hp Mp C₀
  obtain ⟨C,D,v,ch,u,⟨L,δ,l,p,h⟩,z⟩ := Run.success_iid I ht hT he 0
  refine ⟨C,D,v,ch,L,δ,l,p,?_⟩
  filter_upwards [z,h,successful (I:=I) (ht:=ht) (hT:=hT) (Mp:=Mp)
    (C₀:=C₀) (C:=C) (D:=D) ch (Stop.small base ε)] with n a b g
  obtain ⟨d,r⟩ := a
  refine ⟨d,success_meas d,?_,g d⟩
  rw [measureReal_def,success,compl_compl,measure_toMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (r.trans b)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))


end
end NewtonI.Rates

