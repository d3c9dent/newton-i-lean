import CoulombR3.Section3.SeedCord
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

def Kept (q : Branch H) (F₀ : Set (Sym2 (Fin n))) :=
  ∀ e ∈ F₀, ∃ j : Ed q, label q j = e ∧ ¬lost q j

lemma kept (u : Request r B A ε D₀ Z b₀ k i hn hc m₀)
    (s : Result r B A k i hn hc m₀ q) (l : Lane P B U r.p A d bM)
    (f : F₀ ⊆ H.edgeSet) (v : ∀ j ∈ H.edgeSet, j ∈ Pins.actualF (labels hn hc) r.ν ↔ j ∈ F₀) :
    Kept q F₀ := by
  intro e m
  have z := f m
  obtain ⟨j,rfl⟩ := (mem_retained q).mp (marked_retained u s l _ z ((v _ z).mpr m))
  exact ⟨j,rfl,fun w => marked_forest u s l (e:=j.val) ((v _ z).mpr m) (omitted_if
    (edgeSet_mono s.sub.2 j.property) w)⟩

def LocalUse (J : H.coe.Subgraph) (use : Set (Ed q)) :=
  ∀ j ∈ use, j.val ∈ J.edgeSet

lemma discount (tree : q.tree.IsTree) (held : Held tree J) (away : Away o x₀)
    (root : x₀ ∈ J.verts) (paid : Kept q F₀) (onJ : LocalUse J use)
    (pos : 0 < externalMarks J F₀) :
    0 < taxCount F₀ q use (freeEdge tree x₀ root) := by
  obtain ⟨e,m,b⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
  obtain ⟨j,rfl,w⟩ := paid e m
  have g : j.val ∉ J.edgeSet := fun u => b (by rw [Subgraph.edgeSet_map];exact ⟨j.val,u,rfl⟩)
  obtain ⟨t,h⟩ := (show j ∈ Set.range (freeEdge tree x₀ root) by rw [free_range held away root];exact g)
  exact Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [h];exact ⟨w,m,fun s => g (onJ j s)⟩⟩⟩

def save (j : ℕ) := if j = 0 then (0:ℝ) else roughD0/2
def exteriorRate (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ)
    (K : ℝ≥0∞) (H : Full n) (j : ℕ) :=
  Units r B A K ^ H.edgeSet.ncard * ENNReal.ofReal ((n:ℝ)^(-save j))

lemma exterior_small (h : FirstEquality.Stable r B U A n) (tree : q.tree.IsTree)
    (span : q.tree ≤ H.coe) (away : Away o x₀) (root : x₀ ∈ J.verts)
    (t : j = 0 ∨ 0 < taxCount F₀ q use (freeEdge tree x₀ root)) :
    exteriorFee r B U A m₀ tree F₀ use root univ ≤ exteriorRate r B A K H j := by
  have u := Fintype.card_le_of_injective _ (free_inj tree away root)
  have hn := size_split span tree
  refine le_trans (h.group m₀ F₀ use (freeEdge tree x₀ root)) (mul_le_mul' ?_
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le h.one ?_)))
  · exact (pow_le_pow_left' (show unitFee r B A ≤ Units r B A K from le_max_left ..) _).trans
      (pow_le_pow_right₀ (units_one ..) (by omega))
  have v : slowLoss r ≤ -roughD0/2 := by
    unfold slowLoss roughD0; linarith [r.p.hnu_lt,r.hz,r.hu']
  have z := rough_pos
  unfold save
  split
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity) |>.trans (by simp)
  have ge : 1 ≤ (taxCount F₀ q use (freeEdge tree x₀ root) : ℝ) := by
    exact_mod_cast (show 1 ≤ taxCount F₀ q use (freeEdge tree x₀ root) by omega)
  nlinarith

end
end CoulombR3.Section3.Specification
