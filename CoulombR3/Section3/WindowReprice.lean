import CoulombR3.Section3.WindowSwap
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

variable {G₁ : Config (Core a.q a.J) → ℝ≥0∞}

lemma moved {q : Branch H} [IsProbabilityMeasure (probabilities q μ)]
    (j : Ed q) (me : MeasurableSet E) (m : MeasurableSet T) (h : K₁ ≤ μ (label q j) E * K₂) :
    (∫⁻ v, K₁ * omittedIntegral q μ T v ∂Measure.pi (μ ∘ label q)) ≤
    (∫⁻ v, Specification.average q μ (renew μ (label q j) E (T.indicator (fun _ => K₂))) v
      ∂Measure.pi (μ ∘ label q)) := by
  rw [←swap_fee q j me (measurable_const.indicator m)]
  refine lintegral_mono fun v => ?_
  let S := {y | stitch q (v,y) ∈ T}
  have ms : MeasurableSet S := m.preimage ((stitch_meas q).comp (measurable_const.prodMk measurable_id))
  have eq : (fun y => μ (label q j) E * T.indicator (fun _ => K₂) (stitch q (v,y))) =
      S.indicator (fun _ => μ (label q j) E * K₂) := by
    funext y
    by_cases a : y ∈ S
    · rw [indicator_of_mem a,indicator_of_mem (show stitch q (v,y) ∈ T from a)]
    rw [indicator_of_notMem a,indicator_of_notMem (show stitch q (v,y) ∉ T from a),mul_zero]
  rw [Specification.average,eq,lintegral_indicator ms,setLIntegral_const]
  exact mul_le_mul' h le_rfl

lemma movable {j : Sym2 (Fin n)} {t : Pins.Times n}
    (m : renew μ j E (T.indicator (fun _ => K₂)) t ≠ 0) :
    t j ∈ E ∧ ∃ s, update t j s ∈ T := by
  have h : t j ∈ E := by
    by_contra no
    exact m (indicator_of_notMem no _)
  refine ⟨h,?_⟩
  by_contra! b
  unfold renew at m
  rw [indicator_of_mem h] at m
  simp [Set.indicator_of_notMem (b _)] at m

lemma moved_bound {q : Branch H} [IsProbabilityMeasure (probabilities q μ)] (j : Ed q)
    (v : TreeVolume.Times q) :
    Specification.average q μ (renew μ (label q j) E (T.indicator (fun _ => K₂))) v ≤
    K₂ * μ (label q j) univ := by
  calc
    _ ≤ ∫⁻ _y, K₂ * μ (label q j) univ ∂probabilities q μ := by
      refine lintegral_mono fun y => ?_
      unfold renew
      simp only [Set.indicator]
      split
      · rw [←lintegral_const]
        refine lintegral_mono fun _ => ?_
        split <;> first | exact le_rfl | exact bot_le
      exact bot_le
    _ = _ := by simp

include vc in
lemma reprice (ap : 0 < A) (j : Ed a.q) (me : MeasurableSet E) (m : MeasurableSet T)
    (bd : ENNReal.ofReal (inverseTree a.q a.J (Section3.total B A (labels hn hc))) * K₁ ≤
      clocks B A hn hc (label a.q j) E * K₂)
    (live : ∀ t, t (label a.q j) ∈ E → ∀ s, update t (label a.q j) s ∈ T →
      p₁.Lives B U bM d Z A k (b+1) hn hc t ∧
      ∀ z, p₁.RelationAt P (project a.q t) z →
        K₂ * clocks B A hn hc (label a.q j) univ ≤ G₁ (record a (project a.q t) z)) :
    p₁.Transfer B U bM d Z A k (b+1) hn hc T K₁ G₁ := by
  have fin := clocks_finite vc.1
  have norm := prob vc ap
  have g := (mul_le_mul' le_rfl (min_le_left K₁ 1)).trans bd
  rw [weight_id ap vc.1] at g
  refine ⟨_,moved j me m g,?_⟩
  intro t u
  obtain ⟨h,s,y⟩ := movable u
  exact ⟨(live t h s y).1,fun z r => (moved_bound j _).trans ((live t h s y).2 z r)⟩

end
end CoulombR3.Section3.WindowTest
