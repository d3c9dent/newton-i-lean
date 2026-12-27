import CoulombR3.Section3.SeedEntry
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

open Counting
variable {C Y Z₁ z c W : ℝ} {l : ℕ}
attribute [local irreducible] choices Route.overhead sizeConst

def levels (r : Coordinates.Range) (C z Y M L : ℝ) (n : ℕ) :=
  layer (sizeConst r C) (3*z*sizeConst r C) z Y M L n

theorem group_total (r : Coordinates.Range) (hp : 0 < n) (hm : 0 < m)
    (hc : 0 ≤ C) (hz : 0 < z) (Y M L : ℝ) :
    ∑ t : Entries r n, entryFee C Y M L m t ≤
      ∑ l ∈ Finset.range (n+1), levels r C z Y M L n l := by
  rw [Fintype.sum_sigma]
  refine (Finset.sum_le_sum (fun s _ => group_le s r hp hm hc hz Y M L)).trans ?_
  have eq := Start.groups_exact (Fin n)
    (fun j => levels r C z Y M L n j / (n.choose j:ℝ))
  rw [Fintype.card_fin] at eq
  unfold levels at eq ⊢
  rw [eq]
  apply Finset.sum_le_sum
  intro i a
  have u : 0 < (n.choose i:ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp a))
  exact (mul_div_cancel₀ _ u.ne').le

theorem entry_total (r : Coordinates.Range) (hc : 0 < C) (Y M L : ℝ) (ht : 0 < c) :
    ∃ J : ℝ, 0 < J ∧ ∀ n m : ℕ, 0 < n → 0 < m →
      (∑ t : Entries r n, entryFee C Y M L m t) ≤ J * (n:ℝ)^(Y+c) := by
  have h : 0 < sizeConst r C := by unfold sizeConst; positivity
  have h' := mul_pos (Real.exp_pos 1) h
  obtain ⟨η,z,a,b,u,v,w⟩ := choose_exponents M Y h' ht
  have zp : 0 < z := by linarith
  let D := seriesFee (3*z*sizeConst r C) L
  let K := 1 / (1-(Real.exp 1*sizeConst r C)^(1-η)*z^(-η))
  have dh : 0 < D := seriesFee_pos _ _
  have kp : 0 < K := one_div_pos.mpr (sub_pos.mpr w)
  refine ⟨D^η*K,by positivity,?_⟩
  intro n m pn pm
  have nn : 0 < (n:ℝ) := by positivity
  refine (group_total r pn pm hc.le zp Y M L).trans ?_
  let I := levels r C z Y M L n
  have f (i : ℕ) (_ : i < n+1) : 0 ≤ I i := layer_nn h.le zp.le _ _ _ _ _ _
  have l (i : ℕ) (_ : i < n+1) : I i ≤ (Real.exp 1*sizeConst r C)^i * (n:ℝ)^Y :=
    min_le_left .. 
  have l' (i : ℕ) (_ : i < n+1) : z^i * I i ≤ D*(n:ℝ)^M :=
    (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine (summation_rule_interpolation I h' dh zp nn a b f l l' w).trans ?_
  change D^η * _ * K ≤ _
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast pn : (1:ℝ) ≤ n) (by linarith)) (by positivity)

def ValidCost (C Y M L : ℝ) (m : ℕ) (P : Routes r n → ℝ≥0∞) :=
  ∀ t, P t ≤ ENNReal.ofReal (entryFee C Y M L m (encode t))

theorem route_sum (r : Coordinates.Range) (hc : 0 < C) (Y M L : ℝ) (ht : 0 < c) :
    ∃ J : ℝ, 0 < J ∧ ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ P : Routes r n → ℝ≥0∞, ValidCost C Y M L m P →
      ∑ t, P t ≤ ENNReal.ofReal (J * (n:ℝ)^(Y+c)) := by
  obtain ⟨J,u,v⟩ := entry_total r hc Y M L ht
  refine ⟨J,u,?_⟩
  intro n m pn pm P b
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (v n m pn pm))
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => entry_nn hc.le Y M L m t)]
  exact Finset.sum_le_sum_of_injOn encode encode_inj.injOn
    (fun _ _ => Finset.mem_univ _) (fun t _ => b t) (fun _ _ _ => bot_le)

end
end CoulombR3.Section3.Specification
