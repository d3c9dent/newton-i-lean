import CoulombR3.Section3.AnchorCost
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}

variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}

namespace Frame
variable (h : Frame D I)

variable {φ : V → Fin n} {m₁ : Bool} {D₁ : ℝ}

variable (wp : Funds r B U bM l n) (bm : 0 ≤ bM) (card : Fintype.card V ≤ l)
    (pr : r.Prefixes B A P) (ok : Scale r B A P) (num : Numbers r θ η)
    (fld : Kick.Field B L) (profile : U.fits e G₁)
    (small₁ : IsSmall P B A e.left e.right) (small₂ : IsSmall P B A e.right e.left)
    (hs : s ∈ Icc 0 P.t₁) (start : ‖x - recorded P e.left e.right s‖ ≤ primary n)

structure Accurate (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (bM : ℝ) (l : ℕ) (mode : Bool) (P : GroupSystem n) (φ : V → Fin n)
    (L : RoughSpatialField) (X : ℝ → Pair) (p : I → RoughPin) : Prop where
  close : ∀ y t, t ∈ Icc (-B.Tbar) P.t₁ →
    ‖h.walk B L X p y t - actual P (φ y) t‖ ≤ budget r B U bM l mode n
  small : budget r B U bM l mode n < secondary n
  bounded : ∀ y t, t ∈ Kick.span B → ‖h.walk B L X p y t‖ ≤ reach B r U

include wp bm card pr ok num fld profile small₁ small₂ hs start in
lemma estimate (hn : 3 ≤ n) (mode : ModeOK (e:=e) s bM r.p.nu G₁ x m₁)
    (left : φ h.left = e.left) (right : φ h.right = e.right)
    (bd : ∀ y t, t ∈ Icc 0 P.t₁ → ‖history P t (φ y)‖ ≤ sizeR r B)
    (other : ∀ y, h.free y → ∀ j, φ y ≠ j → bulkWeight P B.T A (φ y) j ≤ (n:ℝ)^mu₁)
    (close : h.PinsClose B P φ p (2*primary n)) :
    h.Accurate r B U bM l m₁ P φ L (follow B n (sourceCap B r U) s x) p := by
  have cap : ‖recorded P e.left e.right s‖ ≤ sizeR r B := by
    rw [←left,←right]
    exact max_le (bd _ _ hs) (bd _ _ hs)
  obtain ⟨b,c⟩ := anchor_pair pr ok num (physical pr.first).size profile wp.toCalm bm
    small₁ small₂ hs cap start hn mode
  let X := follow B n (sourceCap B r U) s x
  have tr : h.Tracks B P φ X (primary n) (margin B U bM * weightExtra r n m₁ * primary n) := by
    constructor
    · rw [left]
      exact fun t ht => (norm_fst_le _).trans (c t ht)
    · rw [right]
      exact fun t ht => (norm_snd_le _).trans (c t ht)
    intro y hy t ht
    exact (impulse pr ok mu₁_pos.le wp.pn (other y hy) t ht).trans wp.branch
  have pn : 0 < primary n := Rp _ (zero_lt_one.trans_le wp.pn)
  have x₀ := zero_le_one.trans (margin_nn B U bm)
  have w₀ := zero_le_one.trans (weight_one r wp.pn m₁)
  have accu (y) (t) ht := (h.transport pr fld tr close (by positivity) (by positivity)
    pn.le y t ht).trans (h.affordable wp bm card m₁ y)
  refine ⟨accu,wp.tiny _,h.uniform fld b ?_⟩
  intro y
  have a := (physical pr.first).nn
  have f : actual P (φ y) 0 = history P 0 (φ y) := by simp [actual,castPin,pin]
  exact (norm_le_norm_sub_add _ (actual P (φ y) 0)).trans (add_le_add
    ((accu y 0 ⟨by linarith [B.hTbar],a⟩).trans ((wp.tiny _).le.trans wp.upper))
    (by rw [f]; exact bd _ _ ⟨le_rfl,a⟩))
end Frame

end
end CoulombR3.Section3.Anchor
