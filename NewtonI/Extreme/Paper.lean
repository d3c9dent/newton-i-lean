import NewtonI.Extreme.Full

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

open NewtonI.Rates (success Good active)
variable {d : Draw I ht hT ch Mp C₀ C D n}

lemma separate (μ : Measure (State n)) [IsProbabilityMeasure μ] (U : Set (State n))
    (through : ∀ x ∈ U, x ∈ domain T)
    (h : ∀ z > 0, μ.real (U ∩ high T z) ≤ L/z) :
    ∀ z ≥ 1, μ.real (U ∩ {x | z < inverse T x}) ≤ L/z ∧
      μ.real (U ∩ {x | z < vmax T x}) ≤ L/z^2 := by
  intro z hz
  have a := zero_lt_one.trans_le hz
  refine ⟨(measureReal_mono ?_).trans (h z a),(measureReal_mono ?_).trans (h (z^2) (by positivity))⟩
  · rintro x ⟨u,v⟩
    exact ⟨u,through x u,.inl v⟩
  rintro x ⟨u,v⟩
  exact ⟨u,through x u,.inr (pow_lt_pow_left₀ v a.le (by decide))⟩

/-- Proposition extreme on the Borel event constructed for Proposition rates.
All bounds hold on the same event and for all thresholds simultaneously. -/
theorem p_extreme (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) (he : 0 < ε) :
    let base := Run.setting I ht hT 0
    let η := Stop.totalError base ε
    let hp := Stop.positive base he
    let Mp := seedLimit base
    let C₀ := Descent.threshold (I.ref ht hT) base (dg base η)
    ∃ C D v : ℝ, ∃ ch : FixedChoice (base.withCost v) η hp,
    ∃ L δ K : ℝ, 0 ≤ L ∧ 0 < δ ∧ 0 < K ∧ 0 < dg (base.withCost v) η ∧
      dg (base.withCost v) η < ε/2 ∧
      ∀ᶠ n : ℕ in atTop, ∃ d : Draw I ht hT ch Mp C₀ C D n,
        MeasurableSet (success d) ∧
        (I.iid d.A.n).real (success d)ᶜ ≤ polynomial L δ n ∧
        (∀ x ∈ success d, Good d ε x ∧ peak T ε x ∧
          inverse T x + (vmax T x)^2 ≤ K*(d.A.n:ℝ)^(dg (base.withCost v) η)) ∧
        (∀ z > 0, (I.iid d.A.n).real (success d ∩ high T z) ≤ K / z) ∧
        ∀ z ≥ 1, (I.iid d.A.n).real (success d ∩ {x | z < inverse T x}) ≤ K/z ∧
          (I.iid d.A.n).real (success d ∩ {x | z < vmax T x}) ≤ K/z^2 := by
  intro base η hp Mp C₀
  obtain ⟨C,D,v,ch,L,δ,l,p,a⟩ := Rates.p_rates I ht hT he
  let bg := base.withCost v
  have small : η ≤ ε := Stop.small base ε
  refine ⟨C,D,v,ch,L,δ,cost (I.ref ht hT) bg η C₀,l,p,cost_pos ..,dg_pos bg hp,
    (dg_small bg hp).trans_le (div_le_div_of_nonneg_right small (by norm_num)),?_⟩
  filter_upwards [a,large I ht hT ch small Mp C₀ C D] with n u r
  obtain ⟨d,m,b,g⟩ := u
  obtain ⟨j,t⟩ := r d
  exact ⟨d,m,b,fun x h => ⟨g _ h,(j x h).2,(j x h).1⟩,t,
    separate _ _ (fun x h => (g x h).through) t⟩

/-- Forget the internal parameter choices, while retaining the common
control event and the uniform-in-z joint tail. -/
theorem estimates (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀) (he : 0 < ε) :
    ∃ L δ K : ℝ, 0 ≤ L ∧ 0 < δ ∧ 0 < K ∧
      ∀ᶠ n : ℕ in atTop, ∃ U : Set (State n), MeasurableSet U ∧
        (I.iid n).real Uᶜ ≤ polynomial L δ n ∧
        (∀ x ∈ U, x ∈ domain T ∧ peak T ε x) ∧
        ∀ z > 0, (I.iid n).real (U ∩ high T z) ≤ K / z := by
  obtain ⟨_,_,_,_,L,δ,K,l,p,k,_,_,a⟩ := p_extreme I ht hT he
  refine ⟨L,δ,K,l,p,k,?_⟩
  filter_upwards [a] with n u
  obtain ⟨d,m,b,g,t,_⟩ := u
  have v : ∃ U : Set (State d.A.n), MeasurableSet U ∧
        (I.iid d.A.n).real Uᶜ ≤ polynomial L δ n ∧
        (∀ x ∈ U, x ∈ domain T ∧ peak T ε x) ∧
        ∀ z > 0, (I.iid d.A.n).real (U ∩ high T z) ≤ K / z :=
    ⟨success d,m,b,fun _ h => ⟨(g _ h).1.through,(g _ h).2.1⟩,t⟩
  rw [d.size] at v
  exact v


end
end NewtonI.Extreme
