import CoulombR3.Section3.PlainInstall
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

variable {f₀ : Sym2 (Fin n) → LocalEdge P}

variable {S : Set (State n)}

variable {a₁ T : ℝ}

theorem quotient_le {C a b t N : ℝ} (hc : 0 ≤ C) (hn : 1 ≤ N) (u : a+b ≤ t) :
    ENNReal.ofReal (C*N^a) / ENNReal.ofReal (N^t/2) ≤ ENNReal.ofReal (2*C*N^(-b)) := by
  have p : 0 < N := zero_lt_one.trans_le hn
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    C*N^a / (N^t/2) = (2*C)*N^(a-t) := by rw [Real.rpow_sub p]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by positivity)

def Observation.crossing (w : Observation r B A D₀ Z M₀ n) :=
  ⋃ i ∈ Finset.range (5*r.K), w.occurs i

theorem rank_decay (par : Parameters r r₀ M₀)
    (B : ExtendedBackground) (U : Pins.Calibration) (bM ε d Z D₀ A b₀ : ℝ)
    (k b : ℕ) (fk : K ≠ ⊤) (v : g < 5*r.K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Tables r B U A d bM n →
      Setup r B U bM ε d Z D₀ A b₀ k b n K → ∀ w : Observation r B A D₀ Z M₀ n,
      samples B (Fin n) (w.occurs g) ≤ ENNReal.ofReal (C * (n:ℝ)^(-gain r r₀ M₀ g)) := by
  obtain ⟨C,p,l⟩ := par.total B Z A k b fk v
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [l,eventually_ge_atTop 1] with n u h t q w
  exact (w.markov par q (w.recorded t _ _ _) v).trans
    ((ENNReal.div_le_div_right u _).trans
      (quotient_le p.le (by exact_mod_cast h : (1:ℝ) ≤ n) (par.separation v)))

theorem crossings (par : Parameters r r₀ M₀)
    (B : ExtendedBackground) (U : Pins.Calibration) (bM ε d Z D₀ A b₀ : ℝ)
    (k b : ℕ) (fk : K ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Tables r B U A d bM n →
      Setup r B U bM ε d Z D₀ A b₀ k b n K → ∀ w : Observation r B A D₀ Z M₀ n,
      samples B (Fin n) w.crossing ≤ ENNReal.ofReal (C * (n:ℝ)^(-margin r)) := by
  let I := Finset.range (5*r.K)
  choose! C pos bill using fun g (h : g ∈ (I : Set ℕ)) =>
    rank_decay par B U bM ε d Z D₀ A b₀ k b fk (Finset.mem_range.mp h)
  refine ⟨∑ g ∈ I, C g, Finset.sum_nonneg fun g h => (pos g h).le,?_⟩
  filter_upwards [(Filter.eventually_all_finite I.finite_toSet).mpr bill,
    eventually_ge_atTop 1] with n q z t u w
  have h : (1:ℝ) ≤ n := by exact_mod_cast z
  have p := zero_lt_one.trans_le h
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun i m =>
    mul_nonneg (pos i m).le (Real.rpow_nonneg p.le _))]
  refine (measure_biUnion_finset_le I w.occurs).trans (Finset.sum_le_sum ?_)
  intro i m
  exact (q i m t u w).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg (gain_le ..))) (pos i m).le))

end
end CoulombR3.Section3.FirstEquality
