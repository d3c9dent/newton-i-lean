import CoulombR3.Section3.SpreadMonotone
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Spread
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

structure Occurrence (r : Coordinates.Range) (B : ExtendedBackground) (A b₀ η a₁ b₁ : ℝ)
    (k : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (I₀ D₁ : Full n) (S : Finset (Sym2 (Fin n))) : Prop where
  seed : Reduction.Seed n (Section3.total B A (labels hn hc)) k I₀
  grown : Grown r B A b₀ η k (labels hn hc) I₀ D₁
  cost : Reduction.loss n (Section3.total B A (labels hn hc)) I₀ ≤ r.α
  cy : loopSet ⊤ S
  sub : (↑S : Set _) ⊆ I₀.edgeSet
  full : 1 ≤ graphNullity I₀.coe
  single : graphNullity I₀.coe ≤ 1 → I₀.edgeSet = ↑S ∧
    ∀ e ∈ S, (n:ℝ)^b₁ ≤ Section3.total B A (labels hn hc) e
  test : ∀ h : S.Nonempty, ((n:ℝ)^(2*a₁))⁻¹ ≤ cycleSpan (qtime B A (labels hn hc)) S h *
    cycleMinWeight (Section3.total B A (labels hn hc)) S h

namespace Occurrence
variable (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ D₁ S₀)
include occ
lemma subset : (↑S₀ : Set _) ⊆ D₁.edgeSet := occ.sub.trans (Subgraph.edgeSet_mono occ.grown.done.2.2.1)
lemma positive (e) (h : e ∈ S₀) : 0 < Section3.total B A (labels hn hc) e :=
  occ.seed.2.1 _ (occ.sub h)
lemma loss : Reduction.loss n (Section3.total B A (labels hn hc)) D₁ ≤ debt r := by
  simpa only [zero_add] using occ.grown.cost (x:=0) (by simpa using occ.cost)
lemma grows : graphNullity I₀.coe ≤ graphNullity D₁.coe := by
  rw [rank_formula occ.seed.1,rank_formula occ.grown.done.2.2.2.1]
  exact (rising occ.seed.1 occ.grown.done.1).2.2
lemma one (h : graphNullity D₁.coe ≤ 1) :
    I₀.edgeSet = ↑S₀ ∧ ∀ e ∈ S₀, (n:ℝ)^b₁ ≤ Section3.total B A (labels hn hc) e :=
  occ.single (occ.grows.trans h)

lemma zero (h : graphNullity D₁.coe ≤ 1) (et : 0 ≤ η) (bp : 0 ≤ b₁) :
    Reduction.loss n (Section3.total B A (labels hn hc)) D₁ ≤ 0 := by
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨s,v⟩ := occ.one h
  have u := occ.full
  rw [rank_formula occ.seed.1] at u
  have g := only_grow p et occ.seed.1 u (w:=Section3.total B A (labels hn hc))
    (fun e m => (Real.one_le_rpow p bp).trans (v _ (show e ∈ (↑S₀ : Set _) from s ▸ m))) occ.grown.done.1
    (by rwa [←rank_formula occ.grown.done.2.2.2.1])
  apply Finset.sum_nonpos
  intro e m
  exact max_le le_rfl (neg_nonpos.mpr (div_nonneg
    (Real.log_nonneg (g e ((Set.Finite.mem_toFinset _).mp m))) (Real.log_nonneg p)))
end Occurrence

end
end CoulombR3.Section3.Spread
