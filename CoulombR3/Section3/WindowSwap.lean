import CoulombR3.Section3.WindowRedistribute
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

variable {μ : Sym2 (Fin n) → Measure ℝ} [∀ j, IsFiniteMeasure (μ j)]
  {u : Pins.Times n → ℝ≥0∞} {j₀ : Ed q}
  {T : Set (Pins.Times n)} {E : Set ℝ} {K₀ K₁ K₂ : ℝ≥0∞}

def renew (μ : Sym2 (Fin n) → Measure ℝ) (j : Sym2 (Fin n)) (E : Set ℝ)
    (u : Pins.Times n → ℝ≥0∞) (t : Pins.Times n) :=
  E.indicator (fun _ => ∫⁻ x, u (update t j x) ∂μ j) (t j)

lemma renew_m (j : Sym2 (Fin n)) (me : MeasurableSet E) (m : Measurable u) :
    Measurable (renew μ j E u) :=
  ((m.comp (measurable_update' (a:=j))).lintegral_prod_right').indicator (me.preimage (measurable_pi_apply j))

lemma swap_fee (q : Branch H) [IsProbabilityMeasure (probabilities q μ)] (j : Ed q)
    (me : MeasurableSet E) (m : Measurable u) :
    (∫⁻ v, average q μ (fun t => μ (label q j) E * u t) v ∂Measure.pi (μ ∘ label q)) =
    (∫⁻ v, average q μ (renew μ (label q j) E u) v ∂Measure.pi (μ ∘ label q)) := by
  have hm : Measurable (fun y : TreeVolume.Times q × (Rest (label q) → ℝ) =>
      μ (label q j) E * u (stitch q y)) := measurable_const.mul (m.comp (stitch_meas q))
  have hh := (renew_m (μ:=μ) (label q j) me m).comp (stitch_meas q)
  have inst : ∀ j, IsFiniteMeasure ((μ ∘ label q) j) := fun j => inferInstanceAs (IsFiniteMeasure (μ _))
  unfold Specification.average
  rw [lintegral_lintegral_swap (f:=fun v y => μ (label q j) E * u (stitch q (v,y))) hm.aemeasurable,
    lintegral_lintegral_swap (f:=fun v y => renew μ (label q j) E u (stitch q (v,y))) hh.aemeasurable]
  refine lintegral_congr fun y => ?_
  have mm : Measurable (fun v => u (stitch q (v,y))) :=
    m.comp ((stitch_meas q).comp (measurable_id.prodMk measurable_const))
  refine (integrate_renew (ν₀:=μ ∘ label q) j me mm).trans ?_
  refine lintegral_congr fun v => ?_
  have z : stitch q (v,y) (label q j) = v j := congrFun (project_stitch q v y) j
  unfold renew
  simp only [Function.comp_apply,stitched,z]

lemma prob (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc) (ap : 0 < A) :
    IsProbabilityMeasure (probabilities a.q (clocks B A hn hc)) := by
  have fin := clocks_finite vc.1
  let μ := clocks B A hn hc
  have p : ∀ j, μ j univ ≠ 0 := by
    intro j e
    have f : 0 < (μ j univ).toReal := positive_request ap vc.1 j
    simp [e] at f
  let ν := fun j : Rest (label a.q) => Pins.along H μ j.val
  have pn (j : Rest (label a.q)) : ν j univ ≠ 0 := by
    by_cases z : j.val ∈ H.edgeSet
    · simpa [ν,Pins.along,z] using p j.val
    simp [ν,Pins.along,z]
  have f₂ : ∀ j, IsProbabilityMeasure (probability (ν j)) := fun j => normalized (pn j)
  have f₃ : IsProbabilityMeasure (probabilities a.q μ) := by
    change IsProbabilityMeasure (Measure.pi fun j => probability (ν j)); infer_instance
  exact f₃

end
end CoulombR3.Section3.WindowTest
