import NewtonI.Coarse.Admitted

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
def Centered (P : Trial A) (bg : Physical.Background) (v : Times q) :=
  ∀ j : Ed q, threshold P.N < P.G.w (physicalEdge P q j) →
    |v j - P.G.τ (physicalEdge P q j)| ≤ Predict.slack bg A * P.G.h (physicalEdge P q j)

lemma centered_project (s : P.Stopped) (sub : q.tree ≤ H.coe)
    {pr : P.Prescribed Mp} {iq : PairId A.n → Prop}
    (g : ∀ j ∈ H.edgeSet, u j ∈ P.goodQ bg pr iq j) :
    Centered P bg (project q u) := by
  intro j w
  let e := TreeVolume.label q j
  have t := g e (embed_mem_edgeSet (edgeSet_mono sub j.property))
  have r : P.strongCentreReq pr e := by
    have h := P.L.hlam_lt
    norm_num at h
    refine ⟨(P.proposition_local s).large _ ?_,?_,Or.inr (Or.inl w)⟩
    · exact (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [h])).trans w.le
    exact (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num)).trans w.le
  simp only [goodQ, if_pos r] at t
  exact le_of_not_gt t.2

def Guess (P : Trial A) (B : Kit) (bg : Physical.Background) : Prop :=
  ∀ (e : Edge A.n) (t : ℝ), threshold P.N < P.G.w e → t ∈ edgeSupport P e →
    |t-P.G.τ e| ≤ Predict.slack bg A * P.G.h e →
    Predict.Prediction B.U P e t (Predict.slack bg A)

structure Forecast (P : Trial A) (i j : Fin A.n) (B : Kit) (r : RoughPin) (Z Q : ℝ) : Prop where
  active : r ∈ admitted B P.N
  accurate : Accurate P i j (B.U.force r)
  total : (∫ u, ‖B.U.force r u‖) ≤ Z
  speed : Q/6 ≤ B.U.speed r ∧ B.U.speed r ≤ 2*A.M*Q

lemma Forecast.reverse {r : RoughPin} (h : Forecast P i i₀ B r Z W) :
    Forecast P i₀ i B (turn r) Z W := by
  refine ⟨turn_admitted h.active,?_,?_,?_⟩
  · rw [turn_force]; exact h.accurate.reverse
  · simpa only [turn_force,Pi.neg_apply,norm_neg] using h.total
  rw [turn_speed]
  exact h.speed

lemma seen {b : ℝ} (a : Predict.Prediction B.U P e t b)
    (f : B.T = A.T) (c : b^4 ≤ Z) (k : Z ≤ B.C) :
    Forecast P e.l e.r B (Predict.token P e t) Z (P.G.Q e) := by
  refine ⟨approved f (c.trans k) a,a.hardimp,?_,a.speed⟩
  exact (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (a.data.trans ((mul_le_of_le_one_right (by positivity) (B.U.speed_one _)).trans c))

namespace View
variable (r₁ : View P ch Mp C₀ B p l q x d o v t₀ use z₂)
include r₁

lemma literal (w : Hard P (o.child j) (o.father j)) :
    z₂.1 j = actual o v P j := by
  have a := hard_edge o w
  have f : ¬lost q j := fun l => a.not_ge (bridge_not_fast r₁.scheme r₁.ready o l)
  have u : j.val ∉ q.order.R.edgeSet := fun h =>
    r₁.unpaired a (paired_fuse r₁.scheme.toFrame r₁.ready o h)
  rw [r₁.eq.kept j (not_not.mp f),pinData,ite_eq_right (by simp [u])]

lemma forecast (m : Guess P B bg) (u : Centered P bg v)
    (k : (allowance bg A.n)^4 ≤ B.C) (w : Hard P (o.child j) (o.father j)) :
    Forecast P (o.child j) (o.father j) B (v j,z₂.1 j) ((allowance bg A.n)^4)
      (P.G.Q (physicalEdge P q j)) := by
  have a := hard_edge o w
  have g := r₁.ready.atTime.span (TreeVolume.label q j)
    (embed_mem_edgeSet (edgeSet_mono r₁.scheme.within j.property))
  rw [pad_at] at g
  have n := m _ _ a g (u _ a)
  have h : 0 ≤ Predict.slack bg A := pow_nonneg (by rw [P.scale]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have y := seen n r₁.time (pow_le_pow_left₀ h (paid r₁.ready.choice) 4) k
  rw [r₁.literal w,physical_eq P o] 
  unfold Predict.token at y
  rw [physical_eq P o] at y
  rcases Edge.orientation (o.ne j) with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at y
    exact y
  rw [a,b] at y
  unfold Tree.actual
  rw [Tree.negate P (o.father j).val]
  exact y.reverse

end View

end
end NewtonI.Coarse

