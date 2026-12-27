import CoulombR3.Section3.PlainEncode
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

def layer (C Z₁ z Y M L : ℝ) (n l : ℕ) :=
  min ((Real.exp 1 * C)^l * (n:ℝ)^Y) (seriesFee Z₁ L * (n:ℝ)^M / z^l)

lemma layer_nn (hc : 0 ≤ C) (hp : 0 ≤ z) (Z₁ Y M L : ℝ) (n l : ℕ) :
    0 ≤ layer C Z₁ z Y M L n l := by
  unfold layer
  exact le_min (by positivity) (div_nonneg
    (mul_nonneg (seriesFee_pos _ _).le (by positivity)) (by positivity))

theorem labelled_weight (V : Type) [Fintype V] (hp : 0 < n) (hm : 0 < m)
    (hs : Fintype.card V ≤ 101*m) (hc : 0 ≤ C) (hz : 0 < z) (M L : ℝ) :
    let l := Fintype.card V
    (n.choose l:ℝ) * ((C/n)^l * ((n:ℝ)^M * treeMass V m L)) ≤
      seriesFee (3*z*C) L * (n:ℝ)^M / z^l := by
  intro l
  rw [le_div_iff₀ (by positivity)]
  have pn : 0 ≤ treeMass V m L := Finset.sum_nonneg fun _ _ => prob_nonneg _ _ _
  have hs' := total_layers hm hs (z:=3*z*C) (by positivity) L
  have sn : 0 < (n:ℝ) := by positivity
  calc
    _ ≤ ((n:ℝ)^l/l.factorial * ((C/n)^l * ((n:ℝ)^M * treeMass V m L))) * z^l :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.choose_le_pow_div _ _) (by positivity)) (by positivity)
    _ = ((3*z*C)^l * treeMass V m L) * ((n:ℝ)^M / (3^l*l.factorial)) := by
      rw [div_pow,mul_pow,(mul_pow 3)]
      field_simp
    _ ≤ (3^l * (seriesFee (3*z*C) L * l.factorial)) *
          ((n:ℝ)^M / (3^l*l.factorial)) :=
      mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = _ := by field_simp

theorem labelled_flat (V : Type) [Fintype V] (hp : 0 < n) (hc : 0 ≤ C) (Y : ℝ) :
    let l := Fintype.card V
    (n.choose l:ℝ) * ((C/n)^l * ((n:ℝ)^Y * Fintype.card (Trees V))) ≤
      (Real.exp 1 * C)^l * (n:ℝ)^Y := by
  intro l
  calc
    _ = ((n.choose l:ℝ) * Fintype.card (Trees V)) * ((C/n)^l * (n:ℝ)^Y) := by ring
    _ ≤ ((Real.exp 1 * (n:ℝ))^l) * ((C/n)^l * (n:ℝ)^Y) :=
      mul_le_mul_of_nonneg_right (labelled_trees V n) (by positivity)
    _ = _ := by rw [← mul_assoc,← mul_pow]; field_simp

end
end CoulombR3.Section3.FirstEquality
