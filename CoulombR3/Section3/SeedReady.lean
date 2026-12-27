import CoulombR3.Section3.SeedDues
import CoulombR3.Section3.SeedLocked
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

structure Ready (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM ε d Z D₀ A b₀ η θ : ℝ) (k b n : ℕ) (K : ℝ≥0∞) : Prop where
  setup : Setup r B U bM ε d Z D₀ A b₀ k (b+1) n K
  tables : Tables r B U A d bM n
  select : Selects r B U A bM d ε D₀ Z (lim r.g k η) n
  requests : ExactLocked r B A ε D₀ Z b₀ k n
  grow : Growth r D₀ Z b₀ η k n
  lower : Lower r D₀ Z b₀ ε η k n
  small : η < 1/100
  room : Room r ε θ

variable {a₁ T₁ : ℝ}
theorem install (S : Background.Solution a₁ T₁) (cl : r.Clocks S.extended U bM)
    (e : r.Tiny ε) (s : Pins.Slots r.g r.ν d) (g : r.γ < Restoration.top r)
    (ts : r.Tests b₀ k) (gp : Gaps r) (et : 0 < η) (ep : η < 1/100) (bp : 0 < b₀)
    (small : r.α < 1/10^7*((r.g:ℝ)+1)^(-4:ℤ)) (room : Room r ε θ) :
    ∀ᶠ Z : ℝ in atTop, ∃ D' : ℝ, 0 < D' ∧ selectionCut29 ε ≤ D' ∧ ∀ D₀ : ℝ, 0 < D₀ → D₀ < D' →
      ∀ b : ℕ, ∀ᶠ A : ℝ in 𝓝[>] 0, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ᶠ n : ℕ in atTop, Ready r S.extended U bM ε d Z D₀ A b₀ η θ k b n K := by
  filter_upwards [FirstEquality.install S cl e s g ts gp,
    select_graphs cl e s gp (lim r.g k η),locked_requests ts S.extended,
    growth r et bp small k,lower e b₀ η k] with Z w u t v l
  obtain ⟨D',p',floor',a'⟩ := w
  obtain ⟨D,p,floor,a⟩ := u
  refine ⟨min D' D,lt_min p' p,le_min floor' floor,?_⟩
  intro D₀ dp du b
  filter_upwards [self_mem_nhdsWithin,a' D₀ dp (lt_min_iff.mp du).1 (b+1)] with A ha setup
  obtain ⟨K,fk,su⟩ := setup
  refine ⟨K,fk,?_⟩
  filter_upwards [su,a D₀ dp (lt_min_iff.mp du).2 A ha,t D₀ dp,v D₀ dp,l D₀ dp]
    with n y q₁ q₂ q₃ q₄
  exact ⟨y.2,y.1,q₁,q₂ y.2.win,q₃,q₄,ep,room⟩

end
end CoulombR3.Section3.Specification
