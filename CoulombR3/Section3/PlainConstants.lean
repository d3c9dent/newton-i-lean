import CoulombR3.Section3.PlainScale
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

variable {E : Set (State n × Pins.Times n)} {y : State n} {p : 3 ≤ (n:ℝ)}
    {L : ℝ} {g : ℕ} {t : Pins.Times n}

variable {a : Ticket r g H}

open Counting
variable {C Y Z₁ z c W : ℝ} {l : ℕ}
attribute [local irreducible] choices Ticket.overhead sizeConst

variable {D₁ : ℝ≥0∞}
attribute [local irreducible] Coordinates.Range.g

structure Constants (D : ℝ≥0∞) (r : Coordinates.Range) (B : ExtendedBackground)
    (Z A : ℝ) (k b : ℕ) (K : ℝ≥0∞) : Prop where
  one : 1 ≤ D
  mult : 40 ≤ D
  init : TreeVolume.cap B ≤ D
  chart : Price r B Z k b ≤ D
  unit : Units r B A K ≤ D
  ball : rootMax r B ≤ D
  fin : D ≠ ⊤

theorem constants (r : Coordinates.Range) (B : ExtendedBackground) (Z A : ℝ)
    (k b : ℕ) (fk : K ≠ ⊤) :
    ∃ D, Constants D r B Z A k b K := by
  let S : Finset ℝ≥0∞ := {1,40,TreeVolume.cap B,Price r B Z k b,Units r B A K,rootMax r B}
  have l (x) (h : x ∈ S) : x ≤ S.sup id := Finset.le_sup (f:=id) h
  refine ⟨S.sup id,l _ (by simp [S]),l _ (by simp [S]),l _ (by simp [S]),
    l _ (by simp [S]),l _ (by simp [S]),l _ (by simp [S]),?_⟩
  apply ne_of_lt
  rw [Finset.sup_lt_iff (by simp)]
  intro x h
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
  change x < ⊤
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · simp
  · exact (cap_fin B).lt_top
  · exact (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top).lt_top
  · exact max_lt ENNReal.ofReal_lt_top fk.lt_top
  exact (rootMax_fin r B).lt_top

variable (h : Constants D₁ r B Z A k b K)
include h

lemma Constants.base : unitFee r B A ≤ D₁ := (le_max_left ..).trans h.unit

lemma Constants.free :
    ENNReal.ofReal (freeFee (minR r B) (sizeR r B) B.T A) ≤ D₁ := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h.base
  exact max_le_max le_rfl (le_max_left ..)

lemma Constants.up {m l : ℕ} {x : ℝ≥0∞} (p : x ≤ D₁) (e : m ≤ l) : x^m ≤ D₁^l :=
  (pow_le_pow_left' p _).trans (pow_le_pow_right' h.one e)

lemma Constants.simple (a : Ticket r g H) :
    rootMax r B * (Units r B A K ^ H.edgeSet.ncard) ≤ D₁^((r.g+2)*Fintype.card H.verts) := by
  have p := a.order_pos
  rw [show r.g+2 = 1 + (r.g+1) by omega,add_mul,one_mul,pow_add]
  exact mul_le_mul' (h.ball.trans (le_self_pow₀ h.one p.ne')) (h.up h.unit a.sparsity)

end
end CoulombR3.Section3.FirstEquality
