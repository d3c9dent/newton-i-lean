import NewtonI.Chord.Rates

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}


open TreeVolume.Kick (cast_sub)
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m)
variable {T a₁ F₁ d₁ d₂ p₁' m₁ τ₁ δ u₁ α₁ : ℝ}
  {i₀ : Fin A.n} {p' : I → RoughPin}
  {X : ℝ → Pair} {z₁ z₂' : R3} 
  {ν₁ : I → Measure RoughPin} {ξ : I} {c₀ t₁ t₂ : ℝ}
variable {π₀ : Pilot B n} [Short B]

open CoulombR3.Section3.Anchor (pay)
variable {k₀ : ℝ}
open NewtonI.Seed (mu₁)

namespace Pivot
variable (h : Frame D I)

variable {j : RoughPin} {π : PinsLeft h.slot} {o : Input h.slot}

variable {Y : Pair} {μ : Others h.slot → Measure RoughPin} {E F : Set (Input h.slot)}
  {K₁ K₂ : ℝ≥0∞} {i₁ i₂ : Others h.slot}

variable {H₁ Q D₁ D₂ : ℝ} {Z₁ Y₁ X₁ : ℝ → PhasePoint}

lemma triangle_gain (f : Rates k₀ W C H₁ N) (low : N^(-(1/3:ℝ)) ≤ Q)
    (dist : d ≤ gap N ^ 2) (close : D₁ ≤ 3*broad N)
    (sep : Q*gap N ≤ C*(3*thin N + 2*W*d + D₁))
    (vel : floorV N ≤ D₂ + ((k₀)*d + H₁*Q + 2*thin N))
    (boost : floorV N/2 ≤ D₂ → D₁ ≤ 3*thin N) :
    delay N ≤ d ∧ D₁ ≤ 3*thin N := by
  obtain ⟨a,b,c,d₀,e,_,_⟩ := small_scale f.pn
  have go (u : ℝ) (i : d ≤ u) (j : thin N ≤ u) (k : D₁ ≤ 3*u) :
      Q*gap N ≤ C*sizeFactor W*u := by
    rw [mul_assoc C]
    refine sep.trans (mul_le_mul_of_nonneg_left ?_ f.c)
    unfold sizeFactor
    linarith only [mul_le_mul_of_nonneg_left i f.w,j,k]
  have q : Q ≤ C*sizeFactor W*gap N := by
    apply le_of_mul_le_mul_right _ f.high.2.1
    rw [mul_assoc,←sq]
    exact go _ dist (b.trans (c.trans d₀)) (close.trans (by linarith only [d₀]))
  have z : (k₀)*d + H₁*Q + 2*thin N ≤ floorV N/2 := by
    refine le_trans ?_ f.fast
    linarith only [mul_le_mul_of_nonneg_left (dist.trans e) f.kp,
      mul_le_mul_of_nonneg_left q f.h,f.high.2.2]
  have y := boost (by linarith only [z,vel])
  refine ⟨?_,y⟩
  by_contra! i
  exact f.long.not_ge ((mul_le_mul_of_nonneg_right low f.high.2.1.le).trans
    (go _ i.le b (by linarith only [y,b])))

lemma swap_cost {a b c d : R3}
    (move : ‖(a + b)-(c + d)‖ ≤ 2*D₁) (one : ‖a-b‖ ≤ D₂) (two : ‖c-d‖ ≤ D₂) :
    ‖a-d‖ ≤ D₁+D₂ := by
  have eq : (a+b)-(c+d)+(a-b)+(c-d) = (2:ℝ) • (a-d) := by
    rw [two_smul]; abel
  have h := (norm_add_le ((a+b)-(c+d)+(a-b)) (c-d)).trans
    (add_le_add ((norm_add_le ..).trans (add_le_add move one)) two)
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

lemma move_cost {a b c d : R3}
    (x : ‖a-b‖ ≤ D₁) (y : ‖c-d‖ ≤ D₂) :
    ‖a-d‖ ≤ D₁+‖b-c‖+D₂ :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b c).trans
      (add_le_add x le_rfl)) y)

lemma crossing (tri : Triangle h x y) (pn : 0 < (n:ℝ)) (ht : t ∈ Icc 0 B.T)
    (hs : s ∈ Icc 0 B.T) (o : Input h.slot)
    (rel : ∀ a, a = s ∨ a = t →
      ‖(curve h B π₀ L mode o (h.pred x) a).2 -
        (curve h B π₀ L mode o y a).2‖ ≤ D₂) :
    ‖(curve h B π₀ L mode o (h.pred x) s).2 -
      (curve h B π₀ L mode o y t).2‖ ≤ π₀.space.D.B.Emax*|t-s|+D₂ := by
  apply swap_cost _ (rel s (.inl rfl)) (rel t (.inr rfl))
  let X := followAt π₀.space π₀.D₀ π₀.fixed (h.launch mode o) o.2.1
  have eq (a : ℝ) : (curve h B π₀ L mode o (h.pred x) a).2 +
      (curve h B π₀ L mode o y a).2 = momentum (X a) := by
    obtain ⟨_,i,j,ne⟩ := tri
    unfold Frame.free at i j
    push Not at i j
    unfold curve Frame.travel
    by_cases p : h.pred x = h.left
    · have q := i (fun b => ne (p.trans b.symm))
      rw [p,q,h.walk_left,h.walk_right];rfl
    have q := j p
    have u : y = h.left := by by_contra v;exact ne (q.trans (i v).symm)
    rw [q,u,h.walk_left,h.walk_right,add_comm];rfl
  rw [eq,eq,norm_sub_rev,←mul_assoc]
  have hp : 0 < (π₀.space.n:ℝ) := by rwa [π₀.count]
  have hx (s : ℝ) (hs : s ∈ Icc 0 B.T) : s ∈ Icc 0 π₀.space.D.B.T := by
    change s ∈ Icc 0 π₀.space.T; rwa [π₀.time]
  exact momentum_move hp (hx t ht) (hx s hs) _ _ _ π₀.safe
end Pivot

end
end NewtonI.Chord
