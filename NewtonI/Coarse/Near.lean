import NewtonI.Coarse.Global
import NewtonI.Fan.Present

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {z₂ : Phases (Ed q) × PhasePoint}
  {F₁ : H.verts → ℝ → R3}
  {Y₁ : ∀ y, RoughLeg B.interval D.value (F₁ y)}
  {data : RoughFieldData B.Tbar B.T}
  {W Z : ℝ}
def Live (P : Trial A) (i j : Fin A.n) := P.N^(-alpha0) ≤ P.w i j

lemma small_distance (P : Trial A) {e : Edge A.n}
    (h : (P.G.path e).r t * (P.G.path e).q t ≤ here P.N ^ 2) :
    ‖P.P.y e.l e.r t‖ ≤ here P.N := by
  let r := ‖P.P.y e.l e.r t‖
  let b := ‖P.P.v e.l e.r t‖ + Real.sqrt ((P.N * r)⁻¹)
  have a : r * min 1 (r+b) ≤ here P.N^2 := by
    unfold b
    rw [←add_assoc]
    exact h
  have u : 0 ≤ b := add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have v : 0 ≤ r := norm_nonneg _
  have l : 0 ≤ here P.N := Real.rpow_nonneg P.nn.le _
  have k : here P.N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos P.one (by norm_num)
  change r ≤ here P.N
  rcases min_choice (1:ℝ) (r+b) with d|d
  · rw [d,mul_one] at a
    exact a.trans (by nlinarith)
  rw [d] at a
  nlinarith only [a,mul_nonneg v u,l,v]

lemma reach_radius (s : P.Stopped) (a : P.traceSize) (h : Live P i i₀) :
    ∃ t ∈ P.P.J, ‖P.P.X i t - P.P.X i₀ t‖ ≤ here P.N := by
  have ne : i ≠ i₀ := by
    intro k
    have le := (Real.rpow_pos_of_pos P.nn _).trans_le h
    simp [k,Trial.w,Mask.weight] at le
  unfold Live Trial.w at h
  rw [Mask.value _ ne] at h
  obtain ⟨t,ht,u⟩ := P.radius_trigger s a h
  have z : fanInner P.N ≤ here P.N ^ 2 := by
    unfold here fanInner
    rw [←Real.rpow_mul_natCast P.nn.le]
    exact Real.rpow_le_rpow_of_exponent_le P.one (by norm_num [gamma0])
  have d := small_distance P (e:=Edge.make ne) (t:=t) (u.trans z)
  refine ⟨t,ht,?_⟩
  rcases Edge.orientation ne with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at d;exact d
  rw [a,b] at d
  rw [norm_sub_rev]
  exact d

lemma test_radius (w : P.N^(-alpha0) ≤ P.G.w e) (ht : t ∈ edgeSupport P e)
    (h : t ∉ P.pointBad e (d2 bg)) :
    ‖P.P.y e.l e.r (max t 0)‖ ≤ here P.N := by
  have d : (P.G.path e).clip t = max t 0 :=
    min_eq_right (max_le ht.2 P.P.origin)
  unfold pointBad Weights.Pulse.out at h
  simp only [Set.mem_setOf_eq,not_lt,d] at h
  refine small_distance P (e:=e) (t:=max t 0) (h.trans ?_)
  have a := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos P.nn _) w
    (by norm_num : (-(1:ℝ)/2) ≤ 0)
  refine (mul_le_mul_of_nonneg_left a (Real.rpow_nonneg P.nn.le _)).trans ?_
  rw [←Real.rpow_mul P.nn.le,←Real.rpow_add P.nn,here,←Real.rpow_mul_natCast P.nn.le]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  norm_num [alpha0,beta0,gamma0]
  linarith only [d2_lt bg]


end
end NewtonI.Coarse
