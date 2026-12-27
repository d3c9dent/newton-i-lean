-- Adapted from CoulombR3/Section3/LedgerModel.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerPrefix
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

/-- Test scales. The flag is on in the first range of eq:tworanges.
The fixed and direct allowances are dimensionless. -/
structure Model (V : Type) where
  C : ℝ
  b : ℝ
  base : ℝ
  R : ℝ
  fixed : ℝ
  loss : ℝ
  gain : Bool
  p : Sym2 V → ℝ
  q : Sym2 V → ℝ
  cp : 0 < C
  cut : Cutoffs b base R
  rp : 0 < R
  up : 1 ≤ fixed
  dp : 1 ≤ loss
  pp : ∀ e, 0 < p e
  qp : ∀ e, 0 < q e
  qt : ∀ e, q e ≤ 1

/-- A scene gives each vertex a path determined by its own initial phase.
Fixed paths can ignore that argument entirely. -/
structure Scene (B : Coarse.Kit) (V : Type) where
  data : RoughFieldData B.Tbar B.T
  view : V → PhasePoint → ℝ → PhasePoint
  borel : ∀ x, Measurable (uncurry (view x))
  cont : ∀ x z, ContinuousOn (view x z) (B.interval)

def Scene.lines (L₁ : Scene B V) (P : V → PhasePoint) (x : V) :=
  L₁.view x (P x)

namespace Model
variable (M : Model V)

def rate (e : Sym2 V) := if M.gain then M.q e else 1
def width (i : Bool) (e f : Sym2 V) :=
  if i then sharp M.R (M.p e) (M.p f) else scale M.R (M.p e) (M.q e) (M.p f) (M.q f)

lemma width_ge (i : Bool) (e f : Sym2 V) : M.R ≤ M.width i e f := by
  unfold width sharp scale
  split <;> exact le_max_left ..

lemma rate_pos (e : Sym2 V) : 0 < M.rate e := by
  unfold rate; split
  · exact M.qp e
  exact one_pos

lemma rate_le (e : Sym2 V) : M.rate e ≤ 1 := by
  unfold rate; split
  · exact M.qt e
  exact le_rfl

lemma ranges (e f : Sym2 V) : Ranges (M.p e) (M.q e) (M.p f) (M.q f) :=
  ⟨M.pp _,M.pp _,M.qp _,M.qp _,M.qt _,M.qt _⟩

def pays (e : Sym2 V) := M.base ≤ M.p e * M.q e

def fee := ENNReal.ofReal (M.fixed / M.b)
def direct (e : Sym2 V) := ENNReal.ofReal (M.loss / (M.rate e * M.b))

def cap (B : Coarse.Kit) (X Y : ℝ → PhasePoint) (t : ℝ) (K : ℝ≥0∞) :=
  ∀ i e f, peak (untilTime B t) M.b (M.width i e f) X Y ≤ K

/-- Only restrictions on still present vertices are retained. This avoids
a measurability assumption on the projection of true histories. -/
def window (B : Coarse.Kit) (G : SimpleGraph V) (S : Finset V)
    (H : V → ℝ → PhasePoint) : Set ℝ :=
  {t | t ∈ B.interval ∧
    (∀ x y, G.Adj x y → past B M.C (M.rate s(x,y)) (H x) (H y) t ∧
      M.cap B (H x) (H y) t (M.direct s(x,y))) ∧
    ∀ x ∈ CoulombR3.Section3.TwoChords.CoreGraph.live G S, ∀ y ∈ CoulombR3.Section3.TwoChords.CoreGraph.live G S, x ≠ y → M.cap B (H x) (H y) t M.fee}

def test (H : V → ℝ → PhasePoint) : Sym2 V → ℝ → ℝ≥0∞ :=
  Sym2.lift ⟨fun x y => WIntegrand M.C (M.p s(x,y)) (M.q s(x,y))
      (fun t => (H x t).1) (fun t => (H x t).2)
      (fun t => (H y t).1) (fun t => (H y t).2),
    fun x y => by
      funext t
      dsimp only
      rw [Sym2.eq_swap (a := x) (b := y)]
      exact WIntegrand_comm ..⟩

def mark (B : Coarse.Kit) (G : SimpleGraph V) (S : Finset V)
    (H : V → ℝ → PhasePoint) (e : Sym2 V) :=
  ∫⁻ t in M.window B G S H, M.test H e t

def product (B : Coarse.Kit) (G : SimpleGraph V) (S : Finset V)
    (H : V → ℝ → PhasePoint) :=
  ∏ e ∈ G.edgeFinset, M.mark B G S H e

def cost (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V) (P : V → PhasePoint) :=
  M.product B G S (L₁.lines P)

def ready (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ x ∈ S, L₁.view x = path B L₁.data.field) ∧
  (∀ x ∈ S, ∀ u v, G.Adj x u → G.Adj x v → u ≠ v →
    M.pays s(x,u) ∨ M.pays s(x,v)) ∧
  (M.gain = true → ∀ x y, G.Adj x y → M.pays s(x,y))

variable {M} {L₁ : Scene B V}
lemma ready.erase (a : M.ready L₁ G S) (x : V) :
    M.ready L₁ (G.deleteIncidenceSet x) (S.erase x) := by
  refine ⟨fun i m => a.1 i (Finset.mem_erase.mp m).2,?_,?_⟩
  · exact fun i m u v h l => a.2.1 i (Finset.mem_erase.mp m).2 u v
      (G.deleteIncidenceSet_le _ h) (G.deleteIncidenceSet_le _ l)
  · exact fun t i j m => a.2.2 t i j (G.deleteIncidenceSet_le _ m)

lemma test_pair (M : Model V) (H : V → ℝ → PhasePoint) (x y : V) :
    M.test H s(x,y) = WIntegrand M.C (M.p s(x,y)) (M.q s(x,y))
      (fun t => (H x t).1) (fun t => (H x t).2)
      (fun t => (H y t).1) (fun t => (H y t).2) := rfl
end Model

end
end NewtonI.TwoChords
