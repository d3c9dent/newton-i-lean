import NewtonI.Retry.Path

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Retry
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed
open NewtonI.Speed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}
variable {menu : Menu A bg h₀ k}
variable {f₁ : Edge A.n} {R : ℝ}
variable {j₀ : ℕ}
open Specification (closed shrink twig_dist twig_parent twig_child shrink_matches)
variable {L : RoughSpatialField} {kit : Kit} {graph : SimpleGraph t.J.verts}
  {data : RoughFieldData kit.Tbar kit.T} {marks : Finset (Ed t.q)}

lemma reset_clock {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ kit.interval) (hs₂ : s₂ ∈ kit.interval)
    (h : s₁ = s₂) (p : H.verts → RoughPin) (z : PhasePoint) :
    reset kit t.tree t.origin marks L p hs₁ z = reset kit t.tree t.origin marks L p hs₂ z := by
  subst s₂; rfl

lemma cap_path (env : Stage ch Mp C₀ A kit data) (h : Marks P t.turn marks)
    (pic : Picture P ch Mp C₀ C kit.Tbar t d r tm z) :
    let X := path kit data.field tm (shrink t.J marks) (pins t z) z.2
    (∀ y, ∀ s ∈ kit.interval, ‖(X y s).2‖ ≤ kit.C) ∧
    (∀ y, ∀ s ∈ Icc (-kit.Tbar) P.P.s,
      ‖(phaseAt P (code t y) s).1 - (X y s).1‖ ≤ TreeVolume.allowance P.N) := by
  let p := plant t.tree t.away z.1
  have view := env.view (Seed.scheme t) pic.seen
  have rel := env.relates pic.seen
  have cl : closed t.J marks := fun _ m => pic.guard.grown.stable t.span m h
  have mat := view.pattern h
  have fit : IndexFit t.turn (observedTimes z.1) (observedData z.1 z.2) p :=
    fun j => plant_at t.tree t.away z.1 j
  have hz : p t.origin = 0 := plant_zero ..
  have sp := view.in_span t.origin
  have run := view.playing rel env.field t.tree t.away h fit sp
  have gl := view.global_test rel env.size h fit hz env.field sp t.tree t.away
  have e (y : t.J.verts) (s : ℝ) :
      path kit data.field tm (shrink t.J marks) (pins t z) z.2 y s =
      roughOrbit t.q.tree t.tree t.origin data.field (pulses kit t.tree t.origin marks)
        kit.zero (fun _ => reset kit t.tree t.origin marks data.field p sp z.2) p y.val s := by
    have hs : dial tm z.1 ∈ kit.interval := pic.seen.time ▸ sp
    have u := path_eq (L:=data.field) mat cl hs y s
    have eq : reset kit t.tree t.origin marks data.field p hs z.2 =
        reset kit t.tree t.origin marks data.field p sp z.2 := by
      exact reset_clock hs sp pic.seen.time.symm _ _
    exact u.trans (congrArg (fun b => roughOrbit t.q.tree t.tree t.origin data.field
      (pulses kit t.tree t.origin marks) kit.zero (fun _ => b) p y.val s) eq)
  dsimp only
  constructor
  · intro y s hs
    rw [e]
    exact (gl y.val).2.2 s hs
  intro y s hs
  rw [e]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans
    (Played.roughaccurate view run env.big y.val s hs)


end
end NewtonI.Retry

