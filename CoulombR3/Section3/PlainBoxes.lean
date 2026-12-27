import CoulombR3.Section3.PlainBlocks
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

def boxes (r : Coordinates.Range) (B : ExtendedBackground) (A L : ℝ) (q : Branch H) (j : ℕ) :=
  ((Counting.feasible q.tree (blockCount n) L).card:ℝ≥0∞) *
    (ENNReal.ofReal (blockBill r B A n (Fintype.card (Ed q)) j) * rootMax r B)

theorem Prices.by_all_tags (h : Prices r B U A n) (p : 3 ≤ (n:ℝ))
    (bound : Bounded r B A n) {L : ℝ}
    (a : Restriction r B U bM ε d Z D₀ A k b m₀ o x₀ F₀ use anchor E₀
      (fun _ => TimedAt B p L q))
    (cap : (exceptional F₀ q use).card ≤ j) :
    raw39 r B U A q m₀ F₀ use E₀ ≤ boxes r B A L q j := by
  have fin := laws_fin h.law (zero_lt_one.trans_le h.one) q m₀ F₀ use
  let C := Counting.feasible q.tree (blockCount n) L
  have m : E₀ ⊆ ⋃ t ∈ C, stampedBox r B p q t := by
    rintro ⟨y,z⟩ l
    obtain ⟨e,g⟩ := a y z l
    have v := realized_root bound h.large e.earlier x₀
    rw [← e.reading.root] at v
    exact mem_biUnion g ⟨fun _ _ => rfl,v⟩
  unfold raw39
  refine (measure_mono m).trans ((measure_biUnion_finset_le ..).trans ?_)
  unfold boxes
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [stampedBox,Measure.prod_prod]
  exact mul_le_mul' (h.by_stamp p m₀ F₀ use t cap) (le_max_right ..)

end
end CoulombR3.Section3.FirstEquality
