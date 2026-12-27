import CoulombR3.Section3.SeedCollect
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

variable {sizes : Full n → ℕ} {z : O.S} {C : ℝ}

variable {F : Book r sizes} {ι : Type} [Fintype ι]

def Book.Admits (F : Book r sizes) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM d ε D₀ Z A b₀ η : ℝ) (k b : ℕ) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ≥0∞) (D : ι → Full n)
      (assign : ∀ H : Full n, Fin (sizes H) → Option ι),
    1 ≤ ∑ o, w o ∧ ∀ o,
      (∃ I₀, Grown r B A b₀ η k (labels hn hc) I₀ (D o)) ∧
      ∀ H : Full n, D o ≤ H → ∃ idx, assign H idx = some o ∧
        F.Covers B U bM d ε D₀ Z A b₀ k b hn hc (D o) H idx (w o)

lemma clipped {w : ι → ℝ≥0∞} (p : 1 ≤ ∑ o, w o) : 1 ≤ ∑ o, min (w o) 1 := by
  by_cases h : ∃ o, 1 ≤ w o
  · obtain ⟨o,m⟩ := h
    exact (min_eq_right m).symm.le.trans (Finset.single_le_sum (f:=fun i => min (w i) 1)
      (fun _ _ => bot_le) (Finset.mem_univ o))
  push Not at h
  simpa only [fun o => min_eq_left (h o).le] using p

lemma Book.Admits.paid (h : Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)
    (x : F.Admits B U bM d ε D₀ Z A b₀ η k b O.hn (O.hc z))
    (u : Cases r n sizes → ℝ≥0∞)
    (pay : ∀ j, (F j).Pays O U bM d ε b₀ η k b z.val (u j)) :
    1 ≤ ∑ j, u j := by
  obtain ⟨ι,i₀,w,D,f,bill,entry⟩ := x
  refine (clipped bill).trans (le_trans ?_ (total_part f u))
  refine Finset.sum_le_sum fun o _ => ?_
  obtain ⟨⟨I₀,w₀⟩,g⟩ := entry o
  exact w₀.collect h f o g u pay

theorem Book.markov (h : Ready r B U bM ε d Z D₀ A b₀ η θ k b n K)
    (pay : F.Costs B U A θ) (E : Set (State n)) (O : Observation r B A D₀ Z M₀ n)
    (v : ∀ y ∈ E, ∃ z : O.S, z.val = y ∧ F.Admits B U bM d ε D₀ Z A b₀ η k b O.hn (O.hc z)) :
    samples B (Fin n) E ≤ ∑ j : Cases r n sizes, offer r B Z A ε θ k b K j.1 := by
  choose f m l e using (fun j => (F j).one O h.setup h.tables h.room (pay j) η)
  let W := fun y => ∑ j, f j y
  have mf : Measurable W := Finset.measurable_sum _ (fun _ _ => m _)
  have p := meas_ge_le_lintegral_div (μ:=samples B (Fin n)) mf.aemeasurable one_ne_zero ENNReal.one_ne_top
  rw [div_one] at p
  refine le_trans (measure_mono_ae ?_) (p.trans ?_)
  · filter_upwards [ae_all_iff.mpr e] with y hy
    intro a
    obtain ⟨z,rfl,x⟩ := v y a
    exact x.paid h (fun j => f j z.val) hy
  unfold W
  rw [lintegral_finsetSum _ (fun _ _ => m _)]
  exact Finset.sum_le_sum fun _ _ => l _

end
end CoulombR3.Section3.Specification
