import CoulombR3.Section3.PlainTags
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

def exceptional (F₀ : Set (Sym2 (Fin n))) (q : Branch H) (use : Set (Ed q)) :=
  Finset.univ.filter (fun e => lost q e ∨ discounted F₀ q use e)

lemma exceptional_le (F₀ : Set (Sym2 (Fin n))) (q : Branch H) (use : Set (Ed q)) :
    (exceptional F₀ q use).card ≤ bridges q + taxCount F₀ q use id := by
  unfold exceptional
  rw [Finset.filter_or]
  exact Finset.card_union_le _ _

structure Prices (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (n : ℕ) : Prop extends Stable r B U A n where
  min : minR r B ≤ n
  pos : 0 < A

lemma prices (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (a : 0 < A) : ∀ᶠ n : ℕ in atTop, Prices r B U A n := by
  filter_upwards [stable r B U a,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (minR r B))] with n h l
  exact ⟨h,l,a⟩

lemma Prices.le (h : Prices r B U A n) (q : Branch H) (m₀ : Mode H)
    (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q)) (e : Ed q) :
    laws r B U A q m₀ F₀ use e univ ≤ unitFee r B A := by
  refine (h.toStable.edge m₀ F₀ use e).trans (mul_le_of_le_one_right' ?_)
  split
  · exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos h.one
      (by unfold slowLoss; linarith [r.hz,r.hu',r.p.hnu_lt]))
  exact le_rfl

def blockBill (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n L p : ℕ) :=
  (Counting.freeFee (minR r B) (sizeR r B) B.T A / blockCount n)^L *
    (blockCount n * ceiling r B A)^p

theorem Prices.by_stamp (h : Prices r B U A n) (p : 3 ≤ (n:ℝ))
    (m₀ : Mode H) (F₀ : Set (Sym2 (Fin n))) (use : Set (Ed q))
    (a : Counting.Tags q.tree (blockCount n)) {j : ℕ} (cap : (exceptional F₀ q use).card ≤ j) :
    Measure.pi (laws r B U A q m₀ F₀ use) (univ.pi fun e => stamp B.T p (a e)) ≤
      ENNReal.ofReal (blockBill r B A n (Fintype.card (Ed q)) j) := by
  have fin := laws_fin h.law (zero_lt_one.trans_le h.one) q m₀ F₀ use
  have b : 1 ≤ sizeR r B := (boundsR ..).1
  have c : 0 < minR r B := (boundsR ..).2
  rw [Measure.pi_pi,← ENNReal.ofReal_toReal (a:=∏ e, laws r B U A q m₀ F₀ use e
    (stamp B.T p (a e))) (ENNReal.prod_ne_top fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_prod]
  apply ENNReal.ofReal_le_ofReal
  apply Counting.regular_pin_fees p c b (((div_le_one (by linarith : 0 < (n:ℝ))).mpr
    h.min).trans b) B.hTbar B.hT h.pos (le_max_left ..) _ cap _ (fun _ => ENNReal.toReal_nonneg)
  · intro e m
    have g : ¬lost q e ∧ ¬(tagged F₀ q e ∧ e ∉ use) := by
      change e ∉ exceptional F₀ q use at m
      have m := fun h => m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      unfold discounted at m
      tauto
    exact ⟨a e,by simp only [laws,pinLaw,TreeVolume.tariff,g.1,g.2,↓reduceIte]
                  exact le_rfl⟩
  intro e _
  have x := (measure_mono (subset_univ (stamp B.T p (a e)))).trans (h.le q m₀ F₀ use e)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top x).trans_eq
    (ENNReal.toReal_ofReal (zero_le_one.trans (le_max_left ..)))
end
end CoulombR3.Section3.FirstEquality
