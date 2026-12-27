import CoulombR3.Section3.ChordFibre
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.OneChord
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor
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
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ}

variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ i₁ : Fin n} {x y u v w : V} {j₁ j₂ : I} {p p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} {mode : Bool}
  {ν₁ : I → Measure RoughPin} {ξ : I}

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

def Paid (μ : Others h.slot → Measure RoughPin) (K : ℝ≥0∞) (E : Set (Input h.slot)) :=
  MeasurableSet E ∧ ∀ j Y, Measure.pi μ {π | (j,Y,π) ∈ E} ≤ K

lemma Paid.union (a : Paid h μ K₁ E) (b : Paid h μ K₂ F) : Paid h μ (K₁+K₂) (E ∪ F) :=
  ⟨a.1.union b.1,fun j Y => (measure_union_le {π | (j,Y,π) ∈ E} {π | (j,Y,π) ∈ F}).trans
    (add_le_add (a.2 _ _) (b.2 _ _))⟩

lemma Paid.join {J : Type} [Fintype J] {f : J → Set (Input h.slot)}
    (c : Fintype.card J ≤ l) (a : ∀ i, Paid h μ K (f i)) :
    Paid h μ (l*K) (⋃ i, f i) := by
  refine ⟨MeasurableSet.iUnion fun i => (a i).1,?_⟩
  intro j Y
  change Measure.pi μ ((fun π => (j,Y,π)) ⁻¹' _) ≤ _
  rw [preimage_iUnion]
  refine (measure_iUnion_fintype_le ..).trans ((Finset.sum_le_sum fun i _ => (a i).2 j Y).trans ?_)
  simpa using mul_le_mul' (Nat.cast_le.mpr c : (Fintype.card J:ℝ≥0∞) ≤ l) (le_refl K)

lemma Paid.mono (a : Paid h μ K₁ E) (b : K₁ ≤ K₂) : Paid h μ K₂ E :=
  ⟨a.1,fun _ _ => (a.2 _ _).trans b⟩

def Laws (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (n l : ℕ)
    (μ : Others h.slot → Measure RoughPin) :=
  Fintype.card (Others h.slot) ≤ l ∧
    ∀ i, TreeVolume.Control B.Tbar B.T (extent r B) (ceiling r B A) (fee r B A n) (μ i)

def bulk (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (l : ℕ) :=
  ENNReal.ofReal (ceiling r B A)^l

lemma charge (law : Laws h r B A n l μ) (i : Others h.slot) (me : MeasurableSet E)
    (b : ∀ (j : RoughPin) (Y : Pair) (π : PinsLeft h.slot),
      μ i {q | (j,Y,update π i q) ∈ E} ≤ K) :
    Paid h μ (K * bulk r B A l) E := by
  let : ∀ i, IsFiniteMeasure (μ i) := fun _ => (law.2 _).fin
  refine ⟨me,fun j Y => (roughPi_update_fiber μ i _
    ((measurable_const.prodMk (measurable_const.prodMk measurable_id)) me)
    (b j Y)).trans (mul_le_mul' le_rfl ?_)⟩
  exact many (show 1 ≤ ceiling r B A from le_max_left ..) law.1 (fun y => (law.2 y).mass) _

def slide (r : Coordinates.Range) (B : ExtendedBackground) (A W : ℝ) (n l : ℕ) :=
  ENNReal.ofReal (fee r B A n) * ENNReal.ofReal (B.T - -B.Tbar) *
    ENNReal.ofReal (cost W) * bulk r B A l

lemma paid_watch (law : Laws h r B A n l μ) (pn : 0 < (n:ℝ))
    (field : RoughShortField L B.Tbar B.T) (fine : Fine L B δ)
    (pw : 0 ≤ W) (pos : 0 < d₂) (le : d₂ ≤ d₁) (v x y : V) :
    Paid h μ (slide r B A W n l * ENNReal.ofReal (d₂/d₁))
      (watch h r B U L n mode W δ d₁ d₂ v x y) := by
  have me := watch_m (r:=r) (B:=B) (U:=U) (L:=L) (n:=n) (mode:=mode)
    (W:=W) (δ:=δ) (d₁:=d₁) (d₂:=d₂) h v x y
  by_cases m : h.free v
  · unfold slide
    rw [mul_right_comm _ (bulk ..),mul_assoc _ (ENNReal.ofReal (cost W)),
      ← ENNReal.ofReal_mul' (div_nonneg pos.le (pos.le.trans le))]
    refine charge h law (ticket h v m) me ?_
    intro j Y π
    obtain ⟨m₀,i,c⟩ := (law.2 (ticket h v m)).dom
    refine rough_ordinary_pin_fiber (extent_pos r B) _ m₀ c ?_
      (fun s _ z => fibre h m pn field fine pw pos le _ j Y π s z)
    apply MeasurableSet.preimage me
    refine measurable_const.prodMk (measurable_const.prodMk (Measurable.of_eval ?_))
    intro y
    by_cases a : y = ticket h v m
    · simp [a];exact measurable_id
    simp only [update_of_ne a];exact measurable_const
  refine ⟨me,fun j Y => ?_⟩
  have bad : {π | (j,Y,π) ∈ watch h r B U L n mode W δ d₁ d₂ v x y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun π b => m b.1.1.1
  rw [bad,measure_empty]
  exact bot_le
end Pivot

end
end CoulombR3.Section3.OneChord
