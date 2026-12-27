import CoulombR3.Section3.SeedTest
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}






open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground} {A b₀ : ℝ}
  {i j : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {r : Coordinates.Range}
  {q : Branch H} {m₀ : Mode H} {J : H.coe.Subgraph}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine

open Repeat Reduction
variable {ε D₀ Z : ℝ} {ξ : J.verts} {cut : Option (Sym2 J.verts)}

open TreeVolume
variable {U : Pins.Calibration} {d bM : ℝ} {b : ℕ} {x₀ : H.verts}
  {o : Orientation q} {v : TreeVolume.Times q} {τ : State n → ℝ}
  {μ : Sym2 (Fin n) → Measure ℝ} [∀ e, IsFiniteMeasure (μ e)]

open Restoration
variable {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
  {use : Set (Ed q)} {u : TreeVolume.Times q → H.verts → ℝ}
  {R : Set (State n × TreeVolume.Times q)} {f : State n × TreeVolume.Times q → ℝ≥0∞}
  {t₀ : H.verts → ℝ} {s : ℝ}

variable {ask : GroupSystem n → TreeVolume.Times q → Prop} {K : ℝ≥0∞}
    {E₀ : Set (Config (Ed q))} {M₀ r₀ : ℕ}

variable {anchor : (Ed q → RoughPin) → ℝ} {j₀ : ℕ}

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

variable {p₂ : Test a}
namespace Test
variable (p₂ : Test a) (O : Observation r B A D₀ Z M₀ n)
  (su : Setup r B U bM ε d Z D₀ A b₀ k (b+1) n K) (tab : Tables r B U A d bM n)
include su tab

theorem blocks (η : ℝ) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻ y, f y ∂samples B (Fin n)) ≤ a.blockFee B Z A ε k b ∧
      ∀ᵐ y ∂samples B (Fin n), p₂.Pays O U bM d ε b₀ η k b y (f y) := by
  obtain ⟨R,m,sub,h⟩ := select_core B a.q (a.initial_meas O tab ε b₀ η k b)
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast O.hn
  have z := section_meas (by linarith : 0 < (n:ℝ)) B A O.clock a.turn m
  refine ⟨fun y => ENNReal.ofReal (inflate r H ε r.g 2) * sectionMass B A O.τ a.turn R y,
    measurable_const.mul z,?_,?_⟩
  · rw [lintegral_const_mul _ z,section_total _ _ _ _ m]
    exact mul_le_mul_right ((Route.for_blocks tab.ap p sub).volume su.sur a.isRoot O.clock
      measurable_const m (fun E _ t => su.prices.by_all_tags p su.sur.bound t a.exempt)) _
  filter_upwards [h] with y h
  rintro z rfl v b₂ ⟨f,bd,ok,_⟩
  have vc := f.compatible tab.ap (O.good z)
  rw [←O.start z] at h ⊢
  exact original_charge tab.ap vc bd (by rw [O.start,O.stop]) h m
    (fun t ht => ⟨(z,t),⟨f,ok.sub ht⟩,by simp [Observation.included,O.start]⟩)

theorem fixed (room : Room r ε θ) (pay : p₂.Costs B U A θ) (η : ℝ) :
    ∃ f : State n → ℝ≥0∞, Measurable f ∧
      (∫⁻ y, f y ∂samples B (Fin n)) ≤ a.fixedFee B Z A ε θ k b K ∧
      ∀ᵐ y ∂samples B (Fin n), p₂.Pays O U bM d ε b₀ η k b y (f y) := by
  obtain ⟨R,m,sub,h⟩ := select_core B a.q (p₂.seat.space_meas O tab ε b₀ η k (b+1))
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := O.hn;omega)
  have a₁ := Seat.reveal tab.ap room.vis sub
  obtain ⟨f,mf,cost,le⟩ := weighted_fee (ξ:=a.ξ) (cut:=a.cut)
    su.prices.toStable su.co a.tree a.held a.span a.away a.stay a.kept p₂.seat.onJ
    room.check a.lock a.sound a.sub a.isRoot p₂.seat.loc su.sur O.clock p₂.seat.meas
    m p₂.measurable a₁ (fun _ _ u => u)
  have z := portion_meas p B A O.clock a.turn m mf
  refine ⟨fun y => ENNReal.ofReal (inflate r H ε (delta a.q a.J a.F) 0) *
    portion B A O.τ a.turn R f y,measurable_const.mul z,?_,?_⟩
  · rw [lintegral_const_mul _ z]
    exact mul_le_mul_right (le.trans (mul_le_mul_right (mul_le_mul_right pay _) _)) _
  filter_upwards [h] with y h
  rintro z rfl v b₂ ⟨f₁,bd,ok,t⟩
  exact Seat.Transfer.pay z tab (Pins.eligible_meas
    (tab.tab _ (O.good z).pref) _ _ ok.2.2) f₁ bd t m h cost
end Test

end
end CoulombR3.Section3.Specification
