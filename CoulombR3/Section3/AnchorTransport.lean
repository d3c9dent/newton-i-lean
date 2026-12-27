import CoulombR3.Section3.AnchorLeg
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

def PinsClose (B : ExtendedBackground) (P : GroupSystem n) (φ : V → Fin n)
    (p : I → RoughPin) (d : ℝ) :=
  ∀ i, i ≠ h.slot → (p i).1 ∈ Icc (-B.Tbar) P.t₁ ∧
    ‖(p i).2 - (actual P (φ (h.old i)) (p i).1 -
      actual P (φ (h.before (h.old i))) (p i).1)‖ ≤ d

lemma directs (g : h.free y₁) (m : h.PinsClose B P φ p D₁) :
    let j := h.idx y₁
    (p j).1 ∈ Icc (-B.Tbar) P.t₁ ∧
      ‖h.direct j (p j).2 - (actual P (φ y₁) (p j).1 -
        actual P (φ (h.pred y₁)) (p j).1)‖ ≤ D₁ := by
  intro j
  have d : h.out j = y₁ := h.out_idx g.1
  have u := m j ((h.free_iff j).mp (d.symm ▸ g))
  have e := h.orient j (fun y => actual P (φ y) (p j).1)
  rw [d] at e
  refine ⟨u.1,?_⟩
  rw [←e]
  unfold direct;split
  · exact u.2
  rw [neg_sub_neg,norm_sub_rev]
  exact u.2

structure Tracks (B : ExtendedBackground) (P : GroupSystem n) (φ : V → Fin n) (X : ℝ → Pair)
    (W H₁ : ℝ) : Prop where
  first : ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖(X t).1-actual P (φ h.left) t‖ ≤ H₁
  second : ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖(X t).2-actual P (φ h.right) t‖ ≤ H₁
  others : ∀ i, h.free i → Bound B P (φ i) W

def cascade (B : ExtendedBackground) (k : ℕ) (x d W : ℝ) := (16*amp B)^k * (x+d+W)
lemma cascade_ge (B : ExtendedBackground) (k : ℕ) (x₀ : 0 ≤ H₁) (d : 0 ≤ D₁) (w₀ : 0 ≤ W) :
    H₁+D₁+W ≤ cascade B k H₁ D₁ W := le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith [amp_one B]))

lemma transport (pr : r.Prefixes B A P) (fld : Kick.Field B L)
    (true₁ : h.Tracks B P φ X W H₁) (m : h.PinsClose B P φ p D₁)
    (x₀ : 0 ≤ H₁) (d : 0 ≤ D₁) (w₀ : 0 ≤ W) (y : V) (t : ℝ) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖h.walk B L X p y t - actual P (φ y) t‖ ≤ cascade B (D.dist h.left y) H₁ D₁ W := by
  induction y using WellFounded.induction (measure (D.dist h.left)).wf generalizing t with
  | h y ih =>
    have a := cascade_ge B (D.dist h.left y) x₀ d w₀
    by_cases e : y = h.left
    · subst y
      rw [h.walk_left]
      exact (true₁.first _ ht).trans (by linarith)
    by_cases b : y = h.right
    · subst y
      rw [h.walk_right]
      exact (true₁.second _ ht).trans (by linarith)
    have g : h.free y := ⟨e,b⟩
    let j := h.idx y
    let s := (p j).1
    obtain ⟨hs,acc⟩ := h.directs g m
    have step := h.below y e
    have v := ih (h.pred y) (show D.dist h.left (h.pred y) < D.dist h.left y from
      Nat.lt_of_succ_le step.le) s hs
    let k := D.dist h.left (h.pred y)
    have close : ‖h.walk B L X p y s-actual P (φ y) s‖ ≤ cascade B k H₁ D₁ W + D₁ := by
      have u : h.walk B L X p y s-actual P (φ y) s =
          h.walk B L X p (h.pred y) s - actual P (φ (h.pred y)) s +
          (h.direct j (p j).2 - (actual P (φ y) s-actual P (φ (h.pred y)) s)) := by
        have e : h.walk B L X p y s = h.walk B L X p (h.pred y) s + h.direct j (p j).2 :=
          h.step g B L X p
        rw [e];abel
      rw [u]
      exact (norm_add_le ..).trans (add_le_add v acc)
    rw [h.walk_free g] at close ⊢
    refine (smooth_step _ fld (true₁.others y g) pr hs ht).trans ?_
    rw [←step,cascade,pow_succ]
    have a := cascade_ge B k x₀ d w₀
    unfold cascade k at a close
    linarith only [mul_le_mul_of_nonneg_left close (amp_pos B).le,
      mul_le_mul_of_nonneg_left a (amp_pos B).le,mul_nonneg (amp_pos B).le x₀]
end Frame

end
end CoulombR3.Section3.Anchor
