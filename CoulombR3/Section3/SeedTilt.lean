import CoulombR3.Section3.SeedGrowth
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

def slope (r : Coordinates.Range) (f : Sym2 (Fin n) → LocalEdge P) (D : Full n) :=
  tilt29 n r.α (baseRank r f D)
def volumeZ (r : Coordinates.Range) (B : ExtendedBackground) (A D₀ Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (D : Full n) :=
  selectionZ (Pins.actualF f r.ν) D r.R (slope r f D) (graphWeight r B A D₀ Z f)
def select (r : Coordinates.Range) (B : ExtendedBackground) (A ε D₀ Z : ℝ)
    (f : Sym2 (Fin n) → LocalEdge P) (D : Full n) :=
  chosenAt r B A ε D₀ Z f D (fun _ => (n:ℝ)^(-4*r.α))

def Lower (r : Coordinates.Range) (D₀ Z b₀ ε η : ℝ) (k n : ℕ) :=
  ∀ {B : ExtendedBackground} {A : ℝ} {P : GroupSystem n} {M₀ : ℕ} {hn : 3 ≤ n}
    {hc : P.cls = fun _ => 0} {I D : Full n}, 0 < A → Prepared r B A D₀ Z M₀ hn hc →
    Grown r B A b₀ η k (labels hn hc) I D →
    (n:ℝ)^(-ε) * base r D (Section3.total B A (labels hn hc)) ≤
      volumeZ r B A D₀ Z (labels hn hc) D

theorem lower (e : r.Tiny ε) (b₀ η : ℝ) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ →
    ∀ᶠ n : ℕ in atTop, Lower r D₀ Z b₀ ε η k n := by
  filter_upwards [seed_lower29 e.1 (e.cap.trans (by norm_num)) (lim r.g k η)] with Z t
  intro D₀ dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (t D₀ dp)] with n z
  intro B A P M₀ hn hc I D ap pr w
  have l := track ap pr
  obtain ⟨_,_,_,c,v,_⟩ := w.done
  have a := l.stamp_data (labels hn hc)
  exact (z (Pins.actualF (labels hn hc) r.ν) D c v r.R (w.small.le.trans (below_R r))
    r.α _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le l.old) r.ζ) _ _ a.1 a.2 w.heavy).2

theorem Grown.pick (w : Grown r B A b₀ η k (labels hn hc) I₀ D)
    (sel : Selects r B U A bM d ε D₀ Z (lim r.g k η) n)
    (pr : Prepared r B A D₀ Z M₀ hn hc) :
    let f := labels hn hc
    let Y := select r B A ε D₀ Z f D
    (∀ H ∈ Pins.underlying Y, r.Selected B A ε D₀ Z H f) ∧
    Pins.GoodTimes B U r.base A d bM f (by exact_mod_cast hn) Z r.ζ
      (volumeZ r B A D₀ Z f D) r.g r.ν (slope r f D) Y :=
  sel (by exact_mod_cast hn) P _ pr.pref pr.bound D _ _
    (.inr ⟨w.done.2.2.2.1,w.done.2.2.2.2.1,w.small.le.trans (below_R r),w.heavy,rfl,rfl⟩)

end
end CoulombR3.Section3.Specification
