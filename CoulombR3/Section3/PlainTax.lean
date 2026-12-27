import CoulombR3.Section3.PlainZero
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

def sufficient (B : ExtendedBackground) (A d : ℝ) (M₀ : ℕ) (q : Branch H)
    (P : GroupSystem n) (v : TreeVolume.Times q) :=
  Visible B A P H ∧ Checked B A d P q v ∧ FanPathBound (presentGraph P B.T A) M₀

def largeRank (r₀ M₀ : ℕ) := 100 + packK (2*r₀) M₀

def saved (r₀ M₀ g : ℕ) := if g = 0 then (0:ℝ) else if g < largeRank r₀ M₀ then roughD0 else 40

def loss (r : Coordinates.Range) (r₀ M₀ g : ℕ) :=
  (if g = 0 then (0:ℝ) else 13*r.p.nu*r.g) - saved r₀ M₀ g

def rank (q : Branch H) (F₀ : Set (Sym2 (Fin n))) :=
  (omitted q).card + taxCount F₀ q ∅ id

def Units (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (K : ℝ≥0∞) :=
  max (unitFee r B A) K

lemma units_one (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (K : ℝ≥0∞) :
    1 ≤ Units r B A K := (unit_le r B A).trans (le_max_left ..)

lemma rank_eq (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) (L : Lane P B U r.p A d bM)
    (f : ∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ F₀) :
    Pins.rankH (Pins.actualF (labels hn hc) r.ν) H = rank q F₀ := by
  rw [tax_split s.sub.2 s.tree _ (marked_retained u s L),rank,taxCount]
  congr 2
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,discounted,id_eq,tagged,
    Set.notMem_empty,not_false_eq_true,and_true]
  rw [← f _ (mem_label s.sub.2 e)]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  have he := marked_forest u s L (e:=e.val) h
  apply not_not.mpr
  rw [Order.forest,Plan.tree,edgeSet_deleteEdges]
  exact ⟨edgeSet_mono s.sub.2 e.2,he⟩

lemma saved_free (r : Coordinates.Range) (j l r₀ M₀ : ℕ)
    (a : j+l = 0 ∨ (j+l < largeRank r₀ M₀ ∧ 0 < l) ∨ 100 ≤ l) :
    slowLoss r * l ≤ loss r r₀ M₀ (j+l) := by
  have t : slowLoss r ≤ -(1/2:ℝ) := by unfold slowLoss; linarith [r.p.hnu_lt,r.hz,r.hu']
  have p : 0 ≤ 13*r.p.nu*r.g := by positivity [r.p.hnu_pos]
  have y := mul_le_mul_of_nonneg_right t (Nat.cast_nonneg l)
  unfold loss saved
  have d : roughD0 ≤ 1/2 := by norm_num [roughD0]
  split_ifs
  · have h : l = 0 := by omega
    simp [h]
  · have h : 1 ≤ (l:ℝ) := by exact_mod_cast (show 1 ≤ l by omega)
    linarith
  · have h : 100 ≤ (l:ℝ) := by exact_mod_cast (show 100 ≤ l by omega)
    linarith

end
end CoulombR3.Section3.FirstEquality
