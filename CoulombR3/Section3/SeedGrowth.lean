import CoulombR3.Section3.SeedLift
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

def base (r : Coordinates.Range) (D : Full n) (w : Sym2 (Fin n) → ℝ) :=
  capFactor ((n:ℝ)^r.ζ) w D * ∏ e ∈ Reduction.edges D, w e

def baseRank (r : Coordinates.Range) (f : Sym2 (Fin n) → LocalEdge P) (D : Full n) :=
  seedRank29 (Pins.actualF f r.ν) D

structure Grown (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η : ℝ)
    (k : ℕ) (f : Sym2 (Fin n) → LocalEdge P) (I D : Full n) : Prop where
  done : Ended n η r.α b₀ (Section3.total B A f) r.g k I D
  small : baseRank r f D < r.g
  heavy : (n:ℝ)^(-2:ℝ) ≤ base r D (Section3.total B A f)

def Growth (r : Coordinates.Range) (D₀ Z b₀ η : ℝ) (k n : ℕ) :=
  ∀ {B : ExtendedBackground} {A : ℝ} {P : GroupSystem n} {M₀ : ℕ} {hn : 3 ≤ n}
    {hc : P.cls = fun _ => 0}, 0 < A → Prepared r B A D₀ Z M₀ hn hc →
    ∀ I : Full n, Reduction.Seed n (Section3.total B A (labels hn hc)) k I →
      ∃ D : Full n, Grown r B A b₀ η k (labels hn hc) I D

lemma growth (r : Coordinates.Range) (et : 0 < η) (bp : 0 < b₀)
    (small : r.α < 1/10^7*((r.g:ℝ)+1)^(-4:ℤ)) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → ∀ᶠ n : ℕ in atTop, Growth r D₀ Z b₀ η k n := by
  filter_upwards [grow_of_control r.hk r.hd r.hd' r.hu k et bp r.ha small] with Z h
  intro D₀ dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h D₀ dp)] with n v
  intro B A P M₀ hn hc ap pr I s
  have l := track ap pr
  have a := l.stamp_data (labels hn hc)
  obtain ⟨D,i,t,u⟩ := v (Pins.actualF (labels hn hc) r.ν)
    (Real.one_le_rpow l.old (show 0 ≤ r.ζ by linarith [r.hz,r.p.hlam_pos]))
    _ (l.total_nonneg _) _ a.1 a.2 pr.bound _ s
  exact ⟨D,i,t,u⟩

lemma below_R (r : Coordinates.Range) : r.g ≤ r.R := by
  have a := (rank_range29 r.hk r.hd (r.hd'.trans r.hu)).2.2
  change 4*r.g ≤ r.R at a;omega

lemma Grown.ready (w : Grown r B A b₀ η k (labels hn hc) I₀ D)
    (l : Stop.Track B A P) (ep : η < 1/100) (h : D ≤ H) :
    r.OKSeed B A b₀ k hn hc (D.comap H.hom) := by
  refine ⟨I₀,η,ep,?_⟩
  rw [within h,l.size]
  have e := w.done
  rw [← track_weights (hn:=hn) (hc:=hc) l] at e
  exact e

end
end CoulombR3.Section3.Specification
