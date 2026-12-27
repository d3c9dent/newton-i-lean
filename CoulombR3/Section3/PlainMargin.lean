import CoulombR3.Section3.PlainBudget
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

structure Parameters (r : Coordinates.Range) (r₀ M₀ : ℕ) : Prop where
  star : 40 ≤ roughD0*r₀
  threshold : 10^4*(largeRank r₀ M₀:ℝ)/roughD0 < r.K
  visible : 4/(r.K:ℝ) < alpha0
  cost : (r.g:ℝ)*(r.ζ+24*r.p.lam+13*r.p.nu) < roughD0/100

def margin (r : Coordinates.Range) := min (r.δ/2) (roughD0/4)

lemma rough_pos : 0 < roughD0 := by norm_num [roughD0]
lemma margin_pos (r : Coordinates.Range) : 0 < margin r :=
  lt_min (half_pos r.hd) (by positivity [rough_pos])

lemma above_five (r : Coordinates.Range) (v : g < 5*r.K) :
    -(1/10:ℝ) < rankThreshold r.K r.δ g := by
  have p : 1 ≤ r.K := (by decide : 1 ≤ 10).trans r.hk
  have kp : 0 < (r.K:ℝ) := by exact_mod_cast p
  rcases le_total r.K g with l|l
  · rw [rankThreshold_eq_top _ p _ _ l]
    have a : 0 < (g:ℝ) := by exact_mod_cast (p.trans l)
    have m : (g:ℝ)/(r.K:ℝ) < 5 := (div_lt_iff₀ kp).mpr (by exact_mod_cast v)
    have t := Real.log_le_sub_one_of_pos (div_pos a kp)
    norm_num [rankXi]
    linarith
  unfold rankThreshold
  rw [ite_eq_left l]
  have h : (1+r.δ+1/20)*g/r.K ≤ 1+r.δ+1/20 :=
    (div_le_iff₀ kp).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast l)
      (by positivity [r.hd]))
  linarith

lemma first_limit (r : Coordinates.Range) (v : g < 5*r.K) : g < r.g ∧ g ≤ r.R := by
  have t : ∀ j, j ≤ g → -(30:ℝ) < rankThreshold r.K r.δ j :=
    fun j h => (by norm_num : -(30:ℝ) < -(1/10:ℝ)).trans (above_five r (h.trans_lt v))
  have a : rankThreshold r.K r.δ r.g ≤ -30 := by
    unfold Coordinates.Range.g; exact (first_spec _ _ _).1
  have b : rankThreshold r.K r.δ r.R ≤ -64 := (first_spec (K:=r.K) (by have := r.hk; omega) r.δ _).1
  exact ⟨lt_of_not_ge (fun h => (t _ h).not_ge a),
    le_of_not_gt (fun h => (t _ h.le).not_ge (b.trans (by norm_num)))⟩

namespace Parameters
variable (h : Parameters r r₀ M₀)
include h
lemma nr : 0 < r₀ := by
  by_contra! v
  have := h.star
  rw [Nat.eq_zero_of_le_zero v,Nat.cast_zero,mul_zero] at this
  norm_num at this

lemma small (u : g < largeRank r₀ M₀) :
    1-roughD0/4 < rankThreshold r.K r.δ g := by
  have k := (div_lt_iff₀ rough_pos).mp h.threshold
  have v : (g:ℝ) < largeRank r₀ M₀ := by exact_mod_cast u
  have p : 0 < (r.K:ℝ) := by have := r.hk; positivity
  have q : roughD0 ≤ 1 := by norm_num [roughD0]
  have l : (g:ℝ) ≤ r.K := by nlinarith
  rw [rankThreshold,ite_eq_left (by exact_mod_cast l : g ≤ r.K)]
  have z : (1+r.δ+1/20)*g/r.K < roughD0/4 := by
    rw [div_lt_iff₀ p]
    have y := mul_le_mul_of_nonneg_right (show 1+r.δ+1/20 ≤ 2 by
      linarith [r.hd',r.hu]) (Nat.cast_nonneg (α:=ℝ) g)
    linarith
  linarith [r.hd]
end Parameters

end
end CoulombR3.Section3.FirstEquality
