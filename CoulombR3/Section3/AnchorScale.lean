import CoulombR3.Section3.AnchorLocations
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


variable {a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

variable {I₀ D₀' : Full n} {e f : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {x : Pair} {mode : Bool} {j₀ j₁ : Core a.q a.J}
variable (num : Numbers r θ η) (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)
    (g : Grown r B A b₀ η k (labels hn hc) I₀ (a.J.map H.hom))
    (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : (Seat.zero a).Lives B U bM d Z A k b hn hc t₀)
    (rel : (Seat.zero a).RelationAt P (project a.q t₀) z₂)

namespace Mount
variable (h : Mount a) (att : h.Attached e)
    (u : Only B A hn hc (a.J.map H.hom) e)

variable {y : Input h.slot} {test : Input h.slot → ℝ≥0∞} {mt : Measurable test}

variable (v : h.Witness B U L bM l P mode (record a (project a.q t₀) z₂).1 y)

def width (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) :=
  (2*sizeR r B) * U.Cq

lemma width_pos (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration) :
    0 < width r B U := by unfold width; positivity [zero_lt_one.trans_le U.hq,zero_lt_one.trans_le (size_one r B)]

include vc panel l₀ att
lemma history_bound (ht : t ∈ Icc 0 P.t₁) :
    ‖recorded P e.left e.right t‖ ≤ sizeR r B := by
  rw [←att.1,←att.2]
  have a₁ := (l₀.realizes vc).bounded (s:=t) panel.lit
  exact max_le (a₁ h.left.val ht) (a₁ h.right.val ht)

lemma relative_bound (fit : U.fits e G₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖history P t e.right-history P t e.left‖ ≤ width r B U * e.initialScale := by
  have h₁ := (G₁.hq t ht).2
  rw [fit.2.2.2.1,fit.1] at h₁
  unfold width
  rw [mul_assoc]
  have r₁ := size_one r B
  refine le_trans (b:=2*sizeR r B * P.qScale e.left e.right t) ?_
    (mul_le_mul_of_nonneg_left h₁ (by linarith))
  have h₂ := h.history_bound vc panel l₀ att ht
  rw [norm_sub_rev,GroupSystem.qScale]
  rcases min_choice (1:ℝ) (P.r e.left e.right t + ‖P.vRel e.left e.right t‖ +
    (Real.sqrt (P.N * P.r e.left e.right t))⁻¹) with b|b
  · rw [b,mul_one,two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((norm_fst_le _).trans h₂) ((norm_snd_le _).trans h₂))
  rw [b]
  have q := G₁.hsep t ht
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith))
  exact max_le (show P.r e.left e.right t ≤ _ from
    by linarith [norm_nonneg (P.vRel e.left e.right t),
      inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r e.left e.right t))])
    (show ‖P.vRel e.left e.right t‖ ≤ _ from
      by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r e.left e.right t))])

lemma time_mem : pin (t₀ (name e)) ∈ Icc 0 P.t₁ := by
  have z := (l₀.realizes vc).clock h.slot.val
  have u : project a.q t₀ h.slot.val = t₀ (name e) := congrArg t₀ (h.label_at att)
  rw [u] at z
  exact ⟨le_max_right ..,max_le z.2 (l₀.realizes vc).physical_copy.nn⟩

include num rel u in
lemma velocity (fit : U.fits e G₁) (fast : ¬h.slow) (le : e.initialScale ≤ M) :
    (record a (project a.q t₀) z₂).1 h.slot ∈ Model.smallVelocity (width r B U * M) := by
  let p := (record a (project a.q t₀) z₂).1 h.slot
  have e₁ := h.normal num vc panel l₀ rel att u fast 0
  have ht := h.time_mem vc panel l₀ att
  have r₁ := (h.relative_bound vc panel l₀ att fit ht).trans
    (mul_le_mul_of_nonneg_left le (width_pos ..).le)
  have z : h.direct h.slot (unshear p.1 p.2) =
      history P (pin (t₀ (name e))) e.right-history P (pin (t₀ (name e))) e.left :=
    add_left_cancel (congrArg Prod.snd e₁)
  rw [←z,h.direct_norm] at r₁
  exact (norm_snd_le (unshear p.1 p.2)).trans r₁
end Mount

end
end CoulombR3.Section3.Anchor
