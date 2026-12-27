import CoulombR3.Section3.SpeedEdge
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.VelocityTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {M' W s t S : ℝ} {p p' : V → RoughPin} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

open Pins.Powers
variable {w : Coordinates.Range} {i₀ j₀ : Fin n} {t₁ : ℝ}

variable {D₁ : ℝ} {f : V → Fin n}

lemma path_short (tree : G.IsTree) (o y : V) : G.dist o y < Fintype.card V := by
  have h := (treePath_isPath G tree o y).support_nodup.length_le_card
  rw [Walk.length_support,treePath_length] at h
  exact h

theorem AccuratePins.error (u : AccuratePins B P f tree o p D₁) (bd : 0 ≤ D₁)
    (x : r.Prefixes B A P) (a : Kick.Field B L) (h : ∀ y, Bound B P (f y) W)
    (hs : s ∈ Icc 0 P.t₁) (init : z = history P s (f o))
    (y : V) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    Kick.delta P (f y) (ray B L p tree o s z y) t ≤
      (8*amp B)^(G.dist o y+1)*(W+D₁) := by
  have fit := (prefix_info x.first).2.2.2
  have ph := physical x.first
  have pos := (h o).nonneg ph
  induction y using WellFounded.induction (measure (G.dist o)).wf generalizing t with
  | h y ih =>
    by_cases k : y=o
    · subst y
      have e : Kick.path (ray B L p tree o s z o) s = history P s (f o) :=
        (ray_eq _).trans ((root_eq (to_span fit hs)).trans init)
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      simp only [Kick.path,history] at e₁ e₂
      refine (move _ a (h o) x hs ht).trans ?_
      simp only [Kick.delta,e₁,e₂,sub_self,norm_zero,add_zero,zero_add,dist_self,pow_one]
      have t := amp_pos B
      nlinarith only [mul_nonneg t.le pos,mul_nonneg t.le bd]
    have d : 0 < G.dist o y := Nat.pos_of_ne_zero fun v => k (tree.connected.dist_eq_zero_iff.mp v).symm
    let v := treeParent G tree o y d
    have g : G.dist o v + 1 = G.dist o y := (treeParent_spec _ tree o y d).2
    obtain ⟨m,b⟩ := u y d
    have i : (p y).1 ∈ Kick.span B := ⟨m.1,m.2.trans fit⟩
    have j : pin (p y).1 ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le m.2 ph.nn⟩
    have w := ih v (show G.dist o v < G.dist o y by omega) _ j
    have step := along (ray B L p tree o s z v) (ray B L p tree o s z y)
      (P:=P) (i₀:=f v) (j₀:=f y) (D₁:=D₁) a i (by
        rw [ray_eq,ray_eq,child d i,show treeParent G tree o y d = v from rfl,add_sub_cancel_left]
        exact b)
    refine (move _ a (h y) x j ht).trans ?_
    rw [← g]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (step.trans (add_le_add w le_rfl)) le_rfl)
      (amp_pos _).le) (arithmetic pos bd _)

end
end CoulombR3.Section3.VelocityTest
