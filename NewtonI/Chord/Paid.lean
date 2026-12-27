import NewtonI.Chord.Fibre

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]


structure Tariff where
  extent : ℝ
  ceiling : ℝ
  fee : ℝ
  rpos : 0 < extent
  cap : 1 ≤ ceiling

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {π₁ : Tariff} {l : ℕ} {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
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

def Laws (π₁ : Tariff) (B : Coarse.Kit) (l : ℕ)
    (μ : Others h.slot → Measure RoughPin) :=
  Fintype.card (Others h.slot) ≤ l ∧
    ∀ i, TreeVolume.Control B.Tbar B.T (π₁.extent) (π₁.ceiling) (π₁.fee) (μ i)

def bulk (π₁ : Tariff) (B : Coarse.Kit) (l : ℕ) :=
  ENNReal.ofReal (π₁.ceiling)^l

lemma charge (law : Laws h π₁ B l μ) (i : Others h.slot) (me : MeasurableSet E)
    (b : ∀ (j : RoughPin) (Y : Pair) (π : PinsLeft h.slot),
      μ i {q | (j,Y,update π i q) ∈ E} ≤ K) :
    Paid h μ (K * bulk π₁ B l) E := by
  let : ∀ i, IsFiniteMeasure (μ i) := fun _ => (law.2 _).fin
  refine ⟨me,fun j Y => (roughPi_update_fiber μ i _
    ((measurable_const.prodMk (measurable_const.prodMk measurable_id)) me)
    (b j Y)).trans (mul_le_mul' le_rfl ?_)⟩
  exact many (show 1 ≤ π₁.ceiling from π₁.cap) law.1 (fun y => (law.2 y).mass) _

def slide (π₁ : Tariff) (B : Coarse.Kit) (W : ℝ) (l : ℕ) :=
  ENNReal.ofReal (π₁.fee) * ENNReal.ofReal (B.T - -B.Tbar) *
    ENNReal.ofReal (cost W) * bulk π₁ B l

lemma paid_watch (law : Laws h π₁ B l μ) (pn : 0 < (n:ℝ))
    (field : RoughShortField L B.Tbar B.T) (fine : Fine L B δ)
    (pw : 0 ≤ W) (pos : 0 < d₂) (le : d₂ ≤ d₁) (v x y : V) :
    Paid h μ (slide π₁ B W l * ENNReal.ofReal (d₂/d₁))
      (watch h B π₀ L mode W δ d₁ d₂ v x y) := by
  have me := watch_m (B:=B) (π₀:=π₀) (L:=L) (n:=n) (mode:=mode)
    (W:=W) (δ:=δ) (d₁:=d₁) (d₂:=d₂) h v x y
  by_cases m : h.free v
  · unfold slide
    rw [mul_right_comm _ (bulk ..),mul_assoc _ (ENNReal.ofReal (cost W)),
      ← ENNReal.ofReal_mul' (div_nonneg pos.le (pos.le.trans le))]
    refine charge h law (ticket h v m) me ?_
    intro j Y π
    obtain ⟨m₀,i,c⟩ := (law.2 (ticket h v m)).dom
    refine rough_ordinary_pin_fiber (π₁.rpos) _ m₀ c ?_
      (fun s _ z => fibre h m pn field fine pw pos le _ j Y π s z)
    apply MeasurableSet.preimage me
    refine measurable_const.prodMk (measurable_const.prodMk (Measurable.of_eval ?_))
    intro y
    by_cases a : y = ticket h v m
    · simp [a];exact measurable_id
    simp only [update_of_ne a];exact measurable_const
  refine ⟨me,fun j Y => ?_⟩
  have bad : {π | (j,Y,π) ∈ watch h B π₀ L mode W δ d₁ d₂ v x y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun π b => m b.1.1.1
  rw [bad,measure_empty]
  exact bot_le
end Pivot

end
end NewtonI.Chord
