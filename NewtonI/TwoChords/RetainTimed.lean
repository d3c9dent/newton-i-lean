-- Adapted from CoulombR3/Section3/RetainTimed.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.RetainSpan
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section3.TwoChords (many_marks separate)
variable {B : Coarse.Kit} [NewtonI.Spread.Short B] {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)
open SimpleGraph.Walk Reduction.Blocks

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E H F : Finset (Sym2 V)}
    {p : G.Walk x y} {q : G.Walk y x} {c : G.Walk x x} {n k : ℕ}
    {τ : Sym2 V → ℝ} {d a b : ℝ}

variable {M : Model V} {L₁ : Scene B V} {l : CoulombR3.Section3.TwoChords.CoreGraph.Ring G} {R : ℝ}
    {P : V → PhasePoint} {Y : V → ℝ → PhasePoint} {J : Set ℝ}
    {Ω : Type} [MeasurableSpace Ω] {α β : ℝ≥0∞}
namespace Model

def timeMass (E : Finset (Sym2 V)) (f : (Sym2 V → ℝ) → ℝ≥0∞) :=
  lmarginal (fun _ => (volume : Measure ℝ)) E f 0

def stamped (M : Model V) (E : Finset (Sym2 V)) (J : Set ℝ)
    (Y : V → ℝ → PhasePoint) (τ : Sym2 V → ℝ) :=
  ∏ e ∈ E, J.indicator (M.test Y e) (τ e)

lemma stamped_m (M : Model V) (E : Finset (Sym2 V)) (m : MeasurableSet J)
    (h : ∀ i, Measurable (Y i)) : Measurable (M.stamped E J Y) := by
  apply Finset.measurable_prod
  intro i _
  have g : Family (fun _ : ℝ => Y) := fun j => (h j).comp measurable_snd
  have e : Measurable (M.test Y i) := g.test measurable_id i
  exact (e.indicator m).comp (measurable_pi_apply i)

lemma unstamped (M : Model V) (B : Coarse.Kit) (D : SimpleGraph V) (S : Finset V)
    (h : ∀ i, Measurable (Y i)) (τ : Sym2 V → ℝ) :
    lmarginal (fun _ => (volume : Measure ℝ)) D.edgeFinset
      (M.stamped D.edgeFinset (M.window B D S Y) Y) τ = M.product B D S Y := by
  have g : Family (fun _ : ℝ => Y) := fun j => (h j).comp measurable_snd
  have m : MeasurableSet (M.window B D S Y) := g.window measurable_id
  have e (i : Sym2 V) : Measurable (M.test Y i) := g.test measurable_id i
  unfold stamped
  rw [many_marks (fun i => (M.window B D S Y).indicator (M.test Y i))
    (fun i => (e i).indicator m)]
  exact Finset.prod_congr rfl (fun i _ => lintegral_indicator m _)

def allFree (data : RoughFieldData B.Tbar B.T) (V : Type) : Scene B V where
  data := data
  view _ := path B data.field
  borel _ := (move_m B data.field).comp (measurable_snd.prodMk measurable_fst)
  cont _ z := ((data.field.flow (B.zero) (g:=fun _ => 0) integrableOn_zero).continuousOn z).congr
    (fun _t ht => move_at ht z)

def strict (M : Model V) (B : Coarse.Kit) (G : SimpleGraph V)
    (Y : V → ℝ → PhasePoint) :=
  M.window B G Finset.univ Y ∩
    {t | ∀ i j, i ≠ j → M.cap B (Y i) (Y j) t M.fee}

lemma Family.strict {H₁ : Ω → V → ℝ → PhasePoint} {u : Ω → ℝ}
    (h : Family H₁) (m : Measurable u) :
    Known fun o => u o ∈ M.strict B G (H₁ o) :=
  (h.window m).both (Known.all fun i => Known.all fun j =>
    (Known.const _).imp (cap_m (h i) (h j) m))

lemma strict_off (M : Model V) (B : Coarse.Kit) (G : SimpleGraph V)
    (Y : V → ℝ → PhasePoint) (S : Finset V) :
    M.strict B G Y ⊆ M.window B (outside G S) S Y :=
  fun _ h => ⟨h.1.1,fun i j a => h.1.2.1 i j a.1,fun i _ j _ t => h.2 i j t⟩

def lowPoint (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (R d : ℝ) (P : V → PhasePoint)
    (τ : Sym2 V → ℝ) :=
  let Y := fun i => path B L (P i)
  if P ∈ boxPhase R V ∧ Wide E τ d then
    M.stamped G.edgeFinset (M.strict B G Y) Y τ else 0

def low (M : Model V) (B : Coarse.Kit) (L : RoughSpatialField)
    (G : SimpleGraph V) (E : Finset (Sym2 V)) (R d : ℝ) :=
  ∫⁻ P, timeMass G.edgeFinset (M.lowPoint B L G E R d P)

def high (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V)
    (S : Finset V) (P : V → PhasePoint) :=
  mass S (fun z => timeMass G.edgeFinset (M.stamped G.edgeFinset
    (M.window B G S (L₁.lines z)) (L₁.lines z))) P

theorem high_bound (r : Rooted G S 2) (j : M.ready L₁ G S)
    (l : (CoulombR3.Section3.TwoChords.CoreGraph.live G S).card ≤ 2) (P : V → PhasePoint) :
    M.high L₁ G S P ≤ M.allowance B S.card := by
  have e (z) : timeMass G.edgeFinset (M.stamped G.edgeFinset
      (M.window B G S (L₁.lines z)) (L₁.lines z)) = M.cost L₁ G S z :=
    M.unstamped B G S (fun i => (L₁.borel i).of_uncurry_left) 0
  unfold high
  simp_rw [e]
  exact rank_two r j l P

end Model

end
end NewtonI.TwoChords
