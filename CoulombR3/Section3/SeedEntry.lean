import CoulombR3.Section3.SeedEncode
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

def sizeConst (r : Coordinates.Range) (C : ℝ) := ((choices r:ℝ)+1)*C

attribute [local irreducible] choices Route.overhead sizeConst
def entryFee (C Y M L : ℝ) (m : ℕ) (t : Entries r n) :=
  if Fintype.card t.1 ≤ 101*m then
    (C/n)^Fintype.card t.1 * min ((n:ℝ)^Y) ((n:ℝ)^M * prob t.2.1.val m L) else 0

lemma entry_nn (hc : 0 ≤ C) (Y M L : ℝ) (m : ℕ) (t : Entries r n) :
    0 ≤ entryFee C Y M L m t := by
  unfold entryFee
  split
  · exact mul_nonneg (by positivity) (le_min (by positivity)
      (mul_nonneg (by positivity) (prob_nonneg ..)))
  exact le_rfl

def allTrees (s : Set (Fin n)) (r : Coordinates.Range) (C Y M L : ℝ) (m : ℕ) :=
  ∑ a : Trees s × Details r s, entryFee C Y M L m (r:=r) ⟨s,a⟩

lemma allTrees_le (s : Set (Fin n)) (r : Coordinates.Range)
    (hc : 0 ≤ C) (Y M L : ℝ) (m : ℕ) (f : Trees s → ℝ) (fn : ∀ t, 0 ≤ f t)
    (fe : ∀ t, min ((n:ℝ)^Y) ((n:ℝ)^M * prob (t : Trees s).val m L) ≤ f t) :
    allTrees s r C Y M L m ≤ (sizeConst r C/n)^Fintype.card s * ∑ t, f t := by
  rw [allTrees,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have p : 0 < Fintype.card s := Fintype.card_pos_iff.mpr t.2.connected.nonempty
  have b : (Fintype.card (Details r s):ℝ) ≤ ((choices r:ℝ)+1)^Fintype.card s :=
    (show (Fintype.card (Details r s):ℝ) ≤ (choices r:ℝ)^Fintype.card s by
      exact_mod_cast details_bound r s p).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
  calc
    _ ≤ ∑ _a : Details r s, (C/n)^Fintype.card s * f t := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold entryFee
      split
      · exact mul_le_mul_of_nonneg_left (fe t) (by positivity)
      exact mul_nonneg (by positivity) (fn t)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sizeConst,mul_div_assoc,mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_right b (mul_nonneg (by positivity) (fn t))


abbrev treeList (W : Type) [Fintype W] : Fintype (Trees W) := inferInstance

theorem flat_aux (V : Type) [Fintype V] (hp : 0 < n) (hc : 0 ≤ C) (Y : ℝ)
    (j : Fintype (Trees V)) :
    let l := Fintype.card V
    (n.choose l:ℝ) * ((C/n)^l * ((n:ℝ)^Y * @Fintype.card (Trees V) j)) ≤
      (Real.exp 1 * C)^l * (n:ℝ)^Y := by
  rw [Subsingleton.elim j (treeList V)]
  exact labelled_flat V hp hc Y

theorem weight_aux (V : Type) [Fintype V] (hp : 0 < n) (hm : 0 < m)
    (hs : Fintype.card V ≤ 101*m) (hc : 0 ≤ C) (hz : 0 < z) (M L : ℝ)
    (j : Fintype (Trees V)) :
    let l := Fintype.card V
    (n.choose l:ℝ) * ((C/n)^l * ((n:ℝ)^M * ∑ t ∈ @Finset.univ (Trees V) j, prob t.1 m L)) ≤
      seriesFee (3*z*C) L * (n:ℝ)^M / z^l := by
  rw [Subsingleton.elim j (treeList V)]
  exact labelled_weight V hp hm hs hc hz M L

set_option maxHeartbeats 300000 in
theorem group_le (s : Set (Fin n)) (r : Coordinates.Range) (hp : 0 < n)
    (hm : 0 < m) (hc : 0 ≤ C) (hz : 0 < z) (Y M L : ℝ) :
    allTrees s r C Y M L m ≤
      layer (sizeConst r C) (3*z*sizeConst r C) z Y M L n (Fintype.card s) /
        (n.choose (Fintype.card s):ℝ) := by
  have h : 0 ≤ sizeConst r C := by unfold sizeConst; positivity
  have t : Fintype.card s ≤ n := by
    simpa using Fintype.card_le_of_injective (fun i : s => i.val) Subtype.val_injective
  have v : 0 < (n.choose (Fintype.card s):ℝ) := by exact_mod_cast Nat.choose_pos t
  by_cases u : Fintype.card s ≤ 101*m
  · rw [le_div_iff₀ v,mul_comm,layer]
    apply le_min
    · have a := allTrees_le s r hc Y M L m (fun _ => (n:ℝ)^Y)
        (by intros; positivity) (fun _ => min_le_left ..)
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (Fintype.card (Trees s):ℝ) ((n:ℝ)^Y)] at a
      refine (mul_le_mul_of_nonneg_left a v.le).trans ?_
      exact flat_aux (↥s) hp h Y inferInstance
    · have a := allTrees_le s r hc Y M L m (fun t => (n:ℝ)^M * prob t.val m L)
        (fun _ => mul_nonneg (by positivity) (prob_nonneg ..)) (fun _ => min_le_right ..)
      rw [← Finset.mul_sum] at a
      refine (mul_le_mul_of_nonneg_left a v.le).trans ?_
      exact weight_aux (↥s) hp hm u h hz M L inferInstance
  have e : allTrees s r C Y M L m = 0 := by simp only [allTrees,entryFee,ite_eq_right_iff.mpr (fun a => (u a).elim),Finset.sum_const_zero]
  rw [e]
  exact div_nonneg (layer_nn h hz.le _ _ _ _ _ _) v.le

end
end CoulombR3.Section3.Specification
