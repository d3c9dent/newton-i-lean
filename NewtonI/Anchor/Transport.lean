import NewtonI.Anchor.Leg

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

open NewtonI.Speed (amp amp_one)
open NewtonI.Coarse (vector errAt phaseAt)
open TreeVolume.Kick (cast_sub shear_gap)
variable {φ : V → Fin A.n} {X : ℝ → Pair} {i₀ : Fin A.n}

namespace Frame
variable (h : Frame D I)

def PinsClose (B : Coarse.Kit) (P : Trial A) (φ : V → Fin A.n)
    (p : I → RoughPin) (d : ℝ) :=
  ∀ i, i ≠ h.slot → (p i).1 ∈ Icc (-B.Tbar) P.P.s ∧
    ‖(p i).2 - (phaseAt P (φ (h.old i)) (p i).1 -
      phaseAt P (φ (h.before (h.old i))) (p i).1)‖ ≤ d

lemma directs (g : h.free y₁) (m : h.PinsClose B P φ p D₁) :
    let j := h.idx y₁
    (p j).1 ∈ Icc (-B.Tbar) P.P.s ∧
      ‖h.direct j (p j).2 - (phaseAt P (φ y₁) (p j).1 -
        phaseAt P (φ (h.pred y₁)) (p j).1)‖ ≤ D₁ := by
  intro j
  have d : h.out j = y₁ := h.out_idx g.1
  have u := m j ((h.free_iff j).mp (d.symm ▸ g))
  have e := h.orient j (fun y => phaseAt P (φ y) (p j).1)
  rw [d] at e
  refine ⟨u.1,?_⟩
  rw [←e]
  unfold direct;split
  · exact u.2
  rw [neg_sub_neg,norm_sub_rev]
  exact u.2

structure Tracks (B : Coarse.Kit) (P : Trial A) (φ : V → Fin A.n) (X : ℝ → Pair)
    (W H₁ : ℝ) : Prop where
  first : ∀ t ∈ Icc (-B.Tbar) P.P.s, ‖(X t).1-phaseAt P (φ h.left) t‖ ≤ H₁
  second : ∀ t ∈ Icc (-B.Tbar) P.P.s, ‖(X t).2-phaseAt P (φ h.right) t‖ ≤ H₁
  others : ∀ i, h.free i → ∀ t ∈ P.P.J, ‖Restore.dev P (φ i) t‖ ≤ W

def cascade (bg : Background) (k : ℕ) (x d W : ℝ) := (16*amp bg)^k * (x+d+W)
lemma cascade_ge (bg : Background) (k : ℕ) (x₀ : 0 ≤ H₁) (d : 0 ≤ D₁) (w₀ : 0 ≤ W) :
    H₁+D₁+W ≤ cascade bg k H₁ D₁ W := le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith [amp_one bg]))

lemma transport (pr : A.H = bg.H) (fld : Coarse.Field A B L)
    (true₁ : h.Tracks B P φ X W H₁) (m : h.PinsClose B P φ p D₁)
    (x₀ : 0 ≤ H₁) (d : 0 ≤ D₁) (w₀ : 0 ≤ W) (y : V) (t : ℝ) (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖h.walk B L X p y t - phaseAt P (φ y) t‖ ≤ cascade bg (D.dist h.left y) H₁ D₁ W := by
  induction y using WellFounded.induction (measure (D.dist h.left)).wf generalizing t with
  | h y ih =>
    have a := cascade_ge bg (D.dist h.left y) x₀ d w₀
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
    have close : ‖h.walk B L X p y s-phaseAt P (φ y) s‖ ≤ cascade bg k H₁ D₁ W + D₁ := by
      have u : h.walk B L X p y s-phaseAt P (φ y) s =
          h.walk B L X p (h.pred y) s - phaseAt P (φ (h.pred y)) s +
          (h.direct j (p j).2 - (phaseAt P (φ y) s-phaseAt P (φ (h.pred y)) s)) := by
        have e : h.walk B L X p y s = h.walk B L X p (h.pred y) s + h.direct j (p j).2 :=
          h.step g B L X p
        rw [e];abel
      rw [u]
      exact (norm_add_le ..).trans (add_le_add v acc)
    rw [h.walk_free g] at close ⊢
    refine (smooth_step _ fld (true₁.others y g) pr hs ht).trans ?_
    rw [←step,cascade,pow_succ]
    have a := cascade_ge bg k x₀ d w₀
    unfold cascade k at a close
    linarith only [mul_le_mul_of_nonneg_left close (zero_le_one.trans (amp_one bg)),
      mul_le_mul_of_nonneg_left a (zero_le_one.trans (amp_one bg)),mul_nonneg (zero_le_one.trans (amp_one bg)) x₀]
end Frame

end
end NewtonI.Anchor


