import CoulombR3.Section3.PlainNormalize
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

lemma Ticket.limit (w : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (dp : 0 < D₀) (du : D₀ ≤ 1) :
    Fintype.card H.verts ≤ 101*blockCount n := by
  have h : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have v := Coordinates.graph_size (by linarith) dp w.1.chosen
  rw [Coordinates.edge_count] at v
  have t := mul_le_mul_of_nonneg_right du (log_pos_of_three_le h).le
  have q : Real.log n ≤ blockCount n := Nat.le_ceil _
  have z : (1:ℝ) ≤ blockCount n := by exact_mod_cast one_le_blockCount h
  have l : H.edgeSet.ncard + 1 ≤ 101*blockCount n := by
    have : (H.edgeSet.ncard:ℝ) + 1 ≤ 101*blockCount n := by linarith
    exact_mod_cast this
  have b := (size_tree a.tree).1
  rw [Set.fintypeCard_eq_ncard,← b]
  have u := size_split a.span a.tree
  omega

def due (r : Coordinates.Range) (B : ExtendedBackground) (Z A : ℝ)
    (k b : ℕ) (K : ℝ≥0∞) (r₀ M₀ : ℕ) (t : Tickets r g n) :=
  if Fintype.card t.1.verts ≤ 101*blockCount n then t.2.tariff B Z A k b K r₀ M₀ else 0

theorem dues (r : Coordinates.Range) (B : ExtendedBackground) (Z A : ℝ)
    (k b : ℕ) (fk : K ≠ ⊤) (r₀ M₀ g : ℕ) (ht : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      (∑ t : Tickets r g n, due r B Z A k b K r₀ M₀ t) ≤
      ENNReal.ofReal (D * (n:ℝ)^(exponent r r₀ M₀ g+c)) := by
  obtain ⟨D,h⟩ := constants r B Z A k b fk
  obtain ⟨J,hJ,v⟩ := ticket_sum r (scaleC_pos h) (exponent r r₀ M₀ g)
    (highCost r g) (massCap r Z k b) ht
  refine ⟨J,hJ,?_⟩
  filter_upwards [plain_bridge r B A,eventually_ge_atTop 3] with n e u
  have p : 3 ≤ (n:ℝ) := by exact_mod_cast u
  apply v n (blockCount n) g (by omega) (one_le_blockCount p)
  rintro ⟨H,a⟩
  unfold due
  split
  next l => exact tariff_le h a p e l r₀ M₀
  exact bot_le

end
end CoulombR3.Section3.FirstEquality
