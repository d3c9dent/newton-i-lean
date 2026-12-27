import CoulombR3.Section3.PlainTax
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

def rateBill (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (K : ℝ≥0∞)
    (r₀ M₀ g : ℕ) (H : Full n) :=
  rootMax r B * (Units r B A K ^ H.edgeSet.ncard * ENNReal.ofReal ((n:ℝ)^loss r r₀ M₀ g))

lemma lower_charge (r : Coordinates.Range) (B : ExtendedBackground) (A : ℝ) (K : ℝ≥0∞)
    (H : Full n) (n₁ : 1 ≤ (n:ℝ)) (l : ℕ)
    (a : 13*r.p.nu*r.g - roughD0*l ≤ loss r r₀ M₀ j₀) :
    charge39 r n H.edgeSet.ncard l r.g K ≤ rateBill r B A K r₀ M₀ j₀ H := by
  refine le_trans ?_ (le_mul_of_one_le_left' (show 1 ≤ rootMax r B from le_max_left ..))
  exact mul_le_mul' (pow_le_pow_left' (le_max_right ..) _) (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le n₁ a))

lemma restrict_mono (a : Restriction r B U bM ε d Z D₀ A k b m₀ o x₀ F₀ use anchor E₀ ask)
    {ask' : GroupSystem n → TreeVolume.Times q → Prop} (c : ∀ P v, ask P v → ask' P v) :
    Restriction r B U bM ε d Z D₀ A k b m₀ o x₀ F₀ use anchor E₀ ask' := by
  intro y z m
  obtain ⟨e,t⟩ := a y z m
  exact ⟨e,c _ _ t⟩

theorem pins_estimate (sur : Survey r B U bM ε d Z D₀ A k b n)
    (h : Stable r B U A n) (co : Charges r B U bM ε d Z D₀ A k b n K)
    (nr : 0 < r₀) (rp : 40 ≤ roughD0*r₀)
    (s : q.tree ≤ H.coe) (tree : q.tree.IsTree) (away : Away o x₀)
    (m : MeasurableSet E₀)
    (a : Restriction r B U bM ε d Z D₀ A k b .plain o x₀ F₀ ∅ anchor E₀
      (sufficient B A d M₀ q)) :
    raw39 r B U A q .plain F₀ ∅ E₀ ≤ rateBill r B A K r₀ M₀ (rank q F₀) H := by
  let l := taxCount F₀ q ∅ id
  let j := (omitted q).card
  have eq : rank q F₀ = j+l := rfl
  by_cases z : j+l = 0 ∨ (j+l < largeRank r₀ M₀ ∧ 0 < l) ∨ 100 ≤ l
  · refine (root_bound h sur.bound a).trans (mul_le_mul_right ?_ _)
    refine mul_le_mul' ?_ (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le h.one (saved_free r j l r₀ M₀ z)))
    have b := pow_le_pow_left' (show unitFee r B A ≤ Units r B A K from le_max_left ..)
      (Fintype.card (Ed q))
    exact b.trans (pow_le_pow_right' (units_one ..) (tr_count s).2)
  have nz : j+l ≠ 0 := fun b => z (.inl b)
  by_cases u : j+l < largeRank r₀ M₀
  · have p : 0 < (omitted q).card := show 0 < j by omega
    have b := ((co (m:=.plain) (F₀:=F₀) (use:=∅) away).1 anchor E₀ m
      (restrict_mono a (fun _ _ f => f.1.one s tree o f.2.1 p))).2
    refine b.trans (lower_charge r B A K H h.one 1 ?_)
    simp only [loss,saved,eq,nz,u,↓reduceIte,Nat.cast_one,mul_one,le_refl]
  have t : packK (2*r₀) M₀ ≤ (omitted q).card := by
    unfold largeRank at u; change _ ≤ j; omega
  have b := ((co (m:=.plain) (F₀:=F₀) (use:=∅) away).2.2 anchor E₀ r₀ M₀ m nr
    (restrict_mono a (fun _ _ f => f.1.many s tree f.2.2 f.2.1 t))).2
  refine b.trans (lower_charge r B A K H h.one r₀ ?_)
  simp only [loss,saved,eq,nz,u,↓reduceIte]
  exact sub_le_sub_left rp _
end
end CoulombR3.Section3.FirstEquality
