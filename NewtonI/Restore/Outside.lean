import NewtonI.Restore.Special

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
open Particles Physical Physical.Trial
variable {A : Cover.Family} {P Q : Trial A}
  {s t r y z Z Y d u₀ : ℝ} {i j k : Fin A.n}

open CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open Sync Reduction.Blocks
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y' : H.verts} {D : ℝ}
variable {R₁ : Inputs P Q d D}
open Replay

structure LocalData (P Q : Trial A) (bg : Background) (p : PinLedger.Plan H) (l : List (Move H.verts))
    (u : PairId A.n → ℝ) (d D Y : ℝ) : Prop extends Duo P Q bg p l u d D Y where
  charge : Slow.charge bg A
  f : P.PinFacts bg p.i
  g : Q.PinFacts bg p.i
  a : AtTime P bg H p u
  b : AtTime Q bg H p u
  cells : Cells P Q p
  smallP : ∀ i j, p.M.Adj i j → Slow.Small P (P.label s(i.val,j.val)) (pinLevels bg (p.i+1))
  smallQ : ∀ i j, p.M.Adj i j → Slow.Small Q (P.label s(i.val,j.val)) (pinLevels bg (p.i+1))
  joint : ∀ i j, p.M.Adj i j → ∃ t ∈ P.commonSet Q, rel P Q i.val j.val t = 0
  bp : Border P H d
  bq : Border Q H d

def PairOrAngle (P : Trial A) (bg : Background) (p : PinLedger.Plan H) (i j : H.verts) :=
  p.M.Adj i j ∨ s(i,j) ∈ angularSet P bg p (remaining p)
namespace LocalData
variable (c : LocalData P Q bg p l u d D Y)
include c
lemma spot (a : PairOrAngle P bg p x y') : Spot P x.val y'.val := by
  rcases a with a|a
  · exact .inl (c.smallP _ _ a).listed
  exact .inr (c.f.angle (Finset.mem_filter.mp a).2)

lemma inside (e : H.Adj x y') (ne : ¬ PairOrAngle P bg p x y') :
    Small P Q x.val y'.val D := by
  by_cases m : s(x,y') ∈ p.L
  · exact c.discarded e m
  have ij : p.U.Adj x y' := by
    change s(x,y') ∈ p.U.edgeSet
    rw [PinLedger.Plan.U,edgeSet_deleteEdges]
    exact ⟨e,m⟩
  have n : ¬p.M.Adj x y' := fun h => ne (.inl h)
  have z : s(x,y') ∈ remaining p := Finset.mem_sdiff.mpr
    ⟨edges_iff.mpr ij,fun h => n (edges_iff.mp h)⟩
  have off := (c.est.forest s(x,y') ij n (c.agree _ z)).1
    (fun v => ne (.inr (Finset.mem_filter.mpr ⟨z,v⟩)))
  obtain ⟨ht,zero⟩ := c.pin x y' ij n
  rw [← read_rel P Q e.ne] at zero
  have bound := ends e.ne H.verts x.property y'.property c.held
  have k := ordinary ht bound zero off
  have t := from_edge e.ne k
  have gap := level_gap bg c.left.valid.1
  have g : -(pinParam bg p.i).chi/2 ≤ -100*pinLevels bg (p.i+1) := by
    linarith [pinLevels_pos bg (p.i+1)]
  exact fun _ h => (t _ h).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le P.one g) (mul_nonneg (by norm_num) bound.nn)).trans c.room)

lemma classify (hi : i ∈ H.verts) (ij : i ≠ j) :
    Small P Q i j D ∨ ∃ hj : j ∈ H.verts, PairOrAngle P bg p ⟨i,hi⟩ ⟨j,hj⟩ := by
  by_cases h₀ : s(i,j) ∈ H.edgeSet
  · have h₁ : H.Adj i j := h₀
    have hj : j ∈ H.verts := h₁.symm.fst_mem
    by_cases r : PairOrAngle P bg p ⟨i,hi⟩ ⟨j,hj⟩
    · exact .inr ⟨hj,r⟩
    exact .inl (c.inside (x:=⟨i,hi⟩) (y':=⟨j,hj⟩) h₁ r)
  exact .inl (c.rows.moderate ij (c.bp _ hi _ ij h₀) (c.bq _ hi _ ij h₀))

lemma single (hi : i ∈ H.verts) (ij : i ≠ j) (b : Spot P i j) :
    Partial P Q i j (firstFee P.q.K D) := by
  apply c.rows.one ij
  intro l hl n
  rcases c.classify hi (mem hl) with r|⟨h,a⟩
  · exact r
  exact False.elim (n (unique c.rows.p ij (mem hl) b (c.spot (x:=⟨i,hi⟩) (y':=⟨l,h⟩) a)))

lemma both (e : Edge A.n) (l : e.l ∈ H.verts) (r : e.r ∈ H.verts)
    (b : Spot P e.l e.r) :
    Partial P Q e.l e.r (firstFee P.q.K D) ∧ Partial P Q e.r e.l (firstFee P.q.K D) :=
  ⟨c.single l e.ne b,c.single r e.ne.symm (by rw [Spot,Sym2.eq_swap]; exact b)⟩
end LocalData

end
end NewtonI.Restore

