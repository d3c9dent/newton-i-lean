import CoulombR3.Section3.PlainMass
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

def ball (r : Coordinates.Range) (B : ExtendedBackground) :=
  Metric.closedBall (0 : PhasePoint) (sizeR r B)
def rootMax (r : Coordinates.Range) (B : ExtendedBackground) := max 1 (volume (ball r B))

lemma rootMax_fin (r : Coordinates.Range) (B : ExtendedBackground) :
    rootMax r B ≠ ⊤ :=
  (max_lt (by simp) ((isCompact_closedBall _ _).measure_lt_top)).ne

lemma realized_root (bound : Bounded r B A n) (hn : 3 ≤ n)
    (t : Realizes r B U bM ε d Z D₀ A b₀ k b i q m₀ v t₀ F₀ S₀ P) (x : H.verts) :
    history P ((scene q i v t₀ F₀ S₀).L.anchor x) x.val ∈ ball r B := by
  let j : Fin n := if x.val = ⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have e : x.val ≠ j := by
    unfold j
    split
    · rename_i eq; rw [eq]; simp [Fin.ext_iff]
    assumption
  rw [ball,Metric.mem_closedBall,dist_zero_right]
  exact (bound _ t.prefixes _ _ e _ ⟨le_max_right ..,t.fits _⟩).root

theorem root_bound (h : Stable r B U A n) (bound : Bounded r B A n)
    {anchor : (Ed q → RoughPin) → ℝ}
    (sub : Restriction r B U bM ε d Z D₀ A k b m₀ o x₀ F₀ use anchor E₀ ask) :
    raw39 r B U A q m₀ F₀ use E₀ ≤
      rootMax r B * (unitFee r B A ^ Fintype.card (Ed q) *
        ENNReal.ofReal ((n:ℝ)^(slowLoss r * taxCount F₀ q use id))) := by
  have fin := laws_fin h.law (zero_lt_one.trans_le h.one) q m₀ F₀ use
  have a : E₀ ⊆ univ ×ˢ ball r B := by
    rintro ⟨a,z⟩ m
    obtain ⟨e,_⟩ := sub a z m
    have v := realized_root bound h.large e.earlier x₀
    rw [← e.reading.root] at v
    exact ⟨mem_univ _,v⟩
  unfold raw39
  refine (measure_mono a).trans ?_
  rw [Measure.prod_prod,mul_comm]
  exact mul_le_mul' (le_max_right ..) (h.group m₀ F₀ use id)
end
end CoulombR3.Section3.FirstEquality
