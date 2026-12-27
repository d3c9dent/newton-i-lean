import CoulombR3.Section3.PlainRecorded
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.FirstEquality
open Section1 Section2 SimpleGraph Section2.Sync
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

variable {a : Ticket r g H}

variable {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {S : Set (State n)}

variable {a₁ T : ℝ}

theorem install (S : Background.Solution a₁ T) (cl : r.Clocks S.extended U bM)
    (e : r.Tiny ε) (s : Pins.Slots r.g r.ν d) (g : r.γ < Restoration.top r)
    (ts : r.Tests b₀ k) (gp : Gaps r) :
    ∀ᶠ Z : ℝ in atTop, ∃ D' : ℝ, 0 < D' ∧ selectionCut29 ε ≤ D' ∧ ∀ D₀ : ℝ, 0 < D₀ → D₀ < D' →
      ∀ b : ℕ, ∀ᶠ A : ℝ in 𝓝[>] 0, ∃ K : ℝ≥0∞, K ≠ ⊤ ∧
      ∀ᶠ n : ℕ in atTop, Tables r S.extended U A d bM n ∧
        Setup r S.extended U bM ε d Z D₀ A b₀ k b n K := by
  filter_upwards [surveys cl (curvature S) e s g,proposition_3_10_usecoarse S cl e s g,
    select_graphs cl e s gp k,compiler (ε:=ε) ts cl s] with Z v c u p
  obtain ⟨D,m,floor,w⟩ := u
  refine ⟨min D 1,lt_min m one_pos,le_min floor (selectionCut29_one ε),?_⟩
  intro D₀ dp du b
  have dl := (lt_min_iff.mp du).2.le
  filter_upwards [self_mem_nhdsWithin,v D₀ dp dl k b,c D₀ dp dl k b] with A ha v₁ c₁
  obtain ⟨K,fk,pay⟩ := c₁
  refine ⟨K,fk,?_⟩
  filter_upwards [v₁,pay,cl.table ha s.1 (s.d_lt le_rfl),prices r S.extended U ha,
    w D₀ dp (lt_min_iff.mp du).1 A ha,p D₀ dp A ha,Coordinates.Range.window cl ha s k]
    with n q₁ q₂ q₃ q₄ q₅ q₆ q₇
  exact ⟨⟨ha,q₃⟩,q₁,q₄,q₂,dp,dl,q₅,q₆,q₇⟩

end
end CoulombR3.Section3.FirstEquality
