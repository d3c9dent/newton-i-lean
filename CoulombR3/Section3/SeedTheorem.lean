import CoulombR3.Section3.SeedMarkov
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

variable {sizes : Full n → ℕ} {z : O.S} {C : ℝ}

variable {F : Book r sizes} {ι : Type} [Fintype ι]

variable {X : ∀ {n : ℕ} {P : GroupSystem n}, 3 ≤ n → P.cls = (fun _ => 0) → Prop}

def Covered (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM d ε D₀ Z A b₀ η θ : ℝ) (k b M₀ : ℕ)
    (X : ∀ {n : ℕ} {P : GroupSystem n}, 3 ≤ n → P.cls = (fun _ => 0) → Prop) (C : ℝ) (n : ℕ) :=
  ∃ (sizes : Full n → ℕ) (F : Book r sizes), Modest C θ sizes ∧ F.Costs B U A θ ∧
    ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0},
      Prepared r B A D₀ Z M₀ hn hc → X hn hc → F.Admits B U bM d ε D₀ Z A b₀ η k b hn hc

theorem probability_bound (fk : K ≠ ⊤) (room : Room r ε θ) (cp : 0 ≤ C)
    (use : ∀ᶠ n : ℕ in atTop, Ready r B U bM ε d Z D₀ A b₀ η θ k b n K →
      Covered r B U bM d ε D₀ Z A b₀ η θ k b M₀ X C n)
    (run : ∀ᶠ n : ℕ in atTop, Ready r B U bM ε d Z D₀ A b₀ η θ k b n K) :
    Stop.Rare r B A D₀ Z M₀ X := by
  obtain ⟨D,dp,bd⟩ := dues B Z A k b fk room cp
  intro E occ
  have neg : 0 < -(fixedPower ε θ + θ) := by unfold fixedPower; linarith [room.pos,room.budget]
  refine (Stop.Decay.power dp.le neg).mono ?_
  filter_upwards [occ,run,use,bd] with n o h c l
  obtain ⟨O,e⟩ := o
  obtain ⟨sizes,F,m,cost,ad⟩ := c h
  rw [neg_neg]
  refine le_trans (Book.markov h cost (E n) O ?_) (l sizes m)
  intro y s
  obtain ⟨z,v,x⟩ := e y s
  exact ⟨z,v,ad (O.good z) x⟩

def target (a : Route r H) (C θ : ℝ) (l : ℕ) :=
  C * Real.log n ^ l * (n:ℝ)^(-1-10*θ-12*coarse r H a.mode * insideCost a.q a.J)

def Suffices (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM d ε D₀ Z A b₀ η θ : ℝ) (k b M₀ : ℕ)
    (X : ∀ {n : ℕ} {P : GroupSystem n}, 3 ≤ n → P.cls = (fun _ => 0) → Prop)
    (C L : ℝ) (l n : ℕ) :=
  ∃ (sizes : Full n → ℕ) (F : Book r sizes),
    (∀ H, (sizes H:ℝ) ≤ C^Fintype.card H.verts * (L * Real.log n ^ l)) ∧
    (∀ j, let a := j.1.2
          localCost r B U A a.q a.J a.ξ a.cut a.F (F j).seat.use (F j).majorant ≤
            ENNReal.ofReal (target a L θ l)) ∧
    ∀ {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0},
      Prepared r B A D₀ Z M₀ hn hc → X hn hc → F.Admits B U bM d ε D₀ Z A b₀ η k b hn hc

/-- §3.12, p:seedprob. Both specifications and their assigned requests may
    depend on the full history. Only the list of Borel majorants is fixed. -/
theorem proposition_3_15_seedprob (fk : K ≠ ⊤) (room : Room r ε θ) (cp : 0 ≤ C)
    (lp : 0 ≤ L) (l : ℕ)
    (use : ∀ᶠ n : ℕ in atTop, Ready r B U bM ε d Z D₀ A b₀ η θ k b n K →
      Suffices r B U bM d ε D₀ Z A b₀ η θ k b M₀ X C L l n)
    (run : ∀ᶠ n : ℕ in atTop, Ready r B U bM ε d Z D₀ A b₀ η θ k b n K) :
    Stop.Rare r B A D₀ Z M₀ X := by
  refine probability_bound fk room cp ?_ run
  filter_upwards [use,tendsto_natCast_atTop_atTop.eventually
    (PinMoment.log_budget room.pos lp l),eventually_gt_atTop 0] with n a t q h
  rw [Real.rpow_zero,mul_one] at t
  obtain ⟨sizes,F,m,cost,ad⟩ := a h
  refine ⟨sizes,F,fun H => (m H).trans (mul_le_mul_of_nonneg_left t (by positivity)),?_,ad⟩
  intro j
  refine (cost j).trans (ENNReal.ofReal_le_ofReal ?_)
  have np : 0 < (n:ℝ) := by positivity
  unfold target Route.targetPower
  refine (mul_le_mul_of_nonneg_right t (by positivity)).trans ?_
  rw [← Real.rpow_add np]
  exact le_of_eq (by congr 1; ring)

end
end CoulombR3.Section3.Specification
