import CoulombR3.Section3.SeedWeak
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Specification
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality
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


variable {D : Full n} {b₁ η : ℝ} {R₁ : ℕ}
variable {I₀ : Full n} {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {a : Route r H} {T : Set (Pins.Times n)} {v₀ : Pins.Request n} {W : ℝ}

variable {b₂ : ℝ≥0∞}

variable {O : Observation r B A D₀ Z M₀ n}

variable {p₁ : Seat a} {G₀ : Config (Core a.q a.J) → ℝ≥0∞}
    {b₃ : ℕ} {R' : Set (State n × TreeVolume.Times a.q)}

variable {θ : ℝ} {D₁ : ℝ≥0∞} {r₁ : ℕ}
attribute [local irreducible] Coordinates.Range.g

def debt (r : Coordinates.Range) := 500*((r.g:ℝ)+1)^3*r.α

lemma debt_le (p : 10^8*((r.g:ℝ)+1)^4*r.α < r.p.a) : debt r < r.p.a/10^4 := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by simp : 1 ≤ (r.g:ℝ)+1) (by decide : 3 ≤ 4)) r.ha.le
  have t := r.ha
  unfold debt
  linarith [show 0 ≤ ((r.g:ℝ)+1)^3 * r.α by positivity]

lemma Grown.bought (w : Grown r B A b₀ η k f₀ I₀ D) :
    ∑ e ∈ Reduction.edges D \ Reduction.edges I₀,
      negContrib n (Section3.total B A f₀) e ≤ 400*((r.g:ℝ)+1)^3*r.α := by
  rw [Finset.sum_sdiff_eq_sub (mono_edges w.done.2.2.1),sub_le_iff_le_add',← Reduction.loss,← Reduction.loss]
  exact w.done.2.2.2.2.2

lemma Grown.cost (w : Grown r B A b₀ η k f₀ I₀ D) (l : Reduction.loss n (Section3.total B A f₀) I₀ ≤ x + r.α) :
    Reduction.loss n (Section3.total B A f₀) D ≤ x + debt r := by
  have h := le_mul_of_one_le_left r.ha.le
    (one_le_pow₀ (by simp : 1 ≤ (r.g:ℝ)+1) (n:=3))
  unfold debt
  linarith [w.done.2.2.2.2.2,r.ha]

lemma cycle_seed_loss {v : ℝ} (j : 1 < N) (p : 0 < v)
    (ak : v*m ≤ r.α) (l : I₀.edgeSet.ncard ≤ m)
    (w : Sym2 (Fin n) → ℝ) (lo : ∀ e ∈ I₀.edgeSet, N^(-v) ≤ w e) :
    Reduction.loss N w I₀ ≤ r.α := by
  refine (sparse_loss j p.le (w:=w) (Reduction.edges I₀)
    (fun e he => lo e ((Set.Finite.mem_toFinset _).mp he)) (m:=m)
    ((Finset.card_filter_le ..).trans ((card_edges I₀).le.trans l))).trans ?_
  rwa [mul_comm]

variable {E₁ E₂ : Finset (Sym2 V)}

lemma neg_product (p : 1 < N) (pos : ∀ e ∈ E₁, 0 < w e) :
    (∏ e ∈ E₁, (w e)⁻¹) ≤ N^(∑ e ∈ E₁, negContrib N w e) := by
  have pn := zero_lt_one.trans p
  rw [Real.rpow_def_of_pos pn,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i m => inv_nonneg.mpr (pos i m).le) ?_
  intro e m
  rw [← Real.rpow_def_of_pos pn]
  have t := (rpow_neg_negContrib_le p w (pos e m)).trans (min_le_right ..)
  rw [Real.rpow_neg pn.le] at t
  exact (inv_le_comm₀ (pos e m) (Real.rpow_pos_of_pos pn _)).mpr t

end
end CoulombR3.Section3.Specification
