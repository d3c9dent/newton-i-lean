import CoulombR3.Section3.JoinedWitness
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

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

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ}


open Residence
namespace Paper

variable {α β γ : ℝ≥0∞} {μ Q : ℝ} {e : LocalEdge P}
  {T : Set (Pins.Times n)} {ρ : I → RoughPin → ℝ≥0∞}
  {w₂ : Fin 2 → a.J.verts × a.J.verts} {Z₀ : a.J.verts → PhasePoint}

open CoreGraph
variable {f : Fin 2 → V × V} {i₀ : Fin 2} {g : Frame D I}
    {Y₀ : V → ℝ → PhasePoint} {x₀ y₀ : V} {S : Finset V}
    {h₂ : Slots G (I ⊕ Fin 2)}


variable (rk : 2 ≤ graphNullity (a.J.map H.hom).coe)

variable {I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {a₁ b₁ : ℝ}
    {apex : Option (LocalEdge P)} {M₁ : ℝ}
    {L₁ : Level n (Paper.limit r B) μ C}
    {Y₂ : a.J.verts → ℝ → PhasePoint} {G₁ : SimpleGraph a.J.verts}
    {S₁ : Finset a.J.verts} {h : Mount a}
    {j₁ : Core a.q a.J}
    (occ : Occurrence r B A b₀ η a₁ b₁ k hn hc I₀ (a.J.map H.hom) S₀)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

variable (env : Setting a B U A ε D₀ Z b₀ μ C k hn hc apex)
    (ch : Channels a w₂)
    {s₂ : Slots G₁ (I ⊕ Fin 2)}
    {p₂ : I → RoughPin}
    {Y₃ : a.J.verts → ℝ → PhasePoint}

variable {y₁ : Input h.slot} {mode : Bool} {Q₀ : ℝ}
    (wt : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y₁)
    (att : h.Attached e)
    (only : Only B A hn hc (a.J.map H.hom) e)
    (num : Numbers r θ η)
    (panel : Panel r B U bM ε d Z D₀ A M₁ k b n data)

attribute [local instance high] leftType

structure Margin (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM θ : ℝ) (l n : ℕ) : Prop where
  all : Spread.budget r B l * tolerance n mu₀ θ ≤ thick mu₀ n
  left : ∀ mode, Frame.budget r B U bM l mode n ≤ thick mu₁ n

include num in
lemma margin (B : ExtendedBackground) (U : Pins.Calibration) (bm : 0 ≤ bM) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, Margin r B U bM θ l n := by
  have t := num.funds.2.2
  have m : -(1/2:ℝ)+(θ+mu₀/2) < -(1/2:ℝ)+3*mu₀ := by
    norm_num [mu₀,mu₁] at t ⊢
    linarith
  have a : 3*r.p.nu+(-(1/2:ℝ)+2*mu₁) < -(1/2:ℝ)+3*mu₁ := by
    linarith [Anchor.nu num,mu₁_pos]
  filter_upwards [pay_constant m (Spread.budget r B l),
    pay_constant a (Frame.cost B U bM l),eventually_ge_atTop 1] with n low high size
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast size
  have pos := zero_lt_one.trans_le one
  refine ⟨(mul_le_mul_of_nonneg_left (min_le_right _ _)
    (show 0 ≤ Spread.budget r B l by linarith [budget_low r B l])).trans low,?_⟩
  intro mode
  rw [Real.rpow_add pos,←mul_assoc] at high
  have g : weightExtra r n mode ≤ penalty r n := by
    unfold weightExtra;split;exact le_rfl;exact penalty_one r one
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g
    (zero_le_one.trans (Frame.cost_one B U bm l))) (show 0 ≤ primary n by
      unfold primary Restoration.R;positivity)).trans high

include wt in
lemma high_motion (pn : 0 < (n:ℝ)) (cell : Margin r B U bM θ l n) :
    Allowed a B P mu₁ (h.compare B U L mode y₁) := by
  intro i
  refine ⟨?_,fun t ht => (wt.close h i t ht).trans (cell.left _)⟩
  let x := Anchor.follow B n (sourceCap B r U) (h.launch mode y₁) y₁.2.1
  have z := Residence.coupled B pn (sourceCap B r U) (h.launch mode y₁) y₁.2.1
  change Residence.Moves B (fun t => h.walk B L x (h.bundle y₁) i t)
  by_cases u : i = h.left
  · subst i
    simp only [Frame.walk_left]
    exact z.1
  by_cases v : i = h.right
  · subst i
    simp only [Frame.walk_right]
    exact z.2
  simp only [Frame.walk_free _ (show h.free i from ⟨u,v⟩)]
  exact Residence.free _ _ _

end Paper

end
end CoulombR3.Section3.TwoChords
