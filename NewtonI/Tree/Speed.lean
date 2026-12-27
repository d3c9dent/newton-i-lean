import NewtonI.Tree.Majorant
import CoulombR3.Section3.VolumePhysical

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2 ContDiff
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Tree
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 95000
open NewtonI.Particles Physical Physical.Trial
open CoulombR3.Section3.Coordinates
open NewtonI.Coordinates SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
open CoulombR3.Section3.Coordinates.Range
open Sync Reduction.Blocks Replay TreeVolume
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d s C : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {r : TreeVolume.Rows q x} {use : Set (Ed q)}
  {j : Extra q x → Cell} {a₀ : CoulombR3.Section2.Particles.State A.n}
  {z₀ z₁ : Phases H.verts} {w : FixedLabels p}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size
attribute [local instance high] Replay.liveEq

variable {G B : ℝ}
open Restoration (castPin)
variable {e f : Edge A.n} {t : ℝ}

def physicalEdge (P : Trial A) (q : Branch H) (j : Ed q) := P.label (TreeVolume.label q j)

lemma oriented_key (o : Orientation q) (j : Ed q) :
    TreeVolume.label q j = s((o.child j).val,(o.father j).val) := by
  rw [TreeVolume.label,o.names]; rfl

lemma physical_eq (P : Trial A) (o : Orientation q) (j : Ed q) :
    physicalEdge P q j = Edge.make (o.ne j) := by
  rw [physicalEdge,oriented_key o]
  exact edge_pair _ (o.ne j)

lemma key_edge (P : Trial A) (o : Orientation q) (j : Ed q) :
    Timing.key (physicalEdge P q j) = TreeVolume.label q j := by
  rw [physical_eq P o,key_make,oriented_key o]

lemma edge_speed (P : Trial A) (o : Orientation q) (j : Ed q) :
    ‖(actual o v P j).2‖ =
      ‖P.P.v (physicalEdge P q j).l (physicalEdge P q j).r (max (v j) 0)‖ := by
  rw [physical_eq P o]
  rcases Edge.orientation (o.ne j) with ⟨h,g⟩|⟨h,g⟩
  · rw [h,g]; rfl
  rw [h,g]
  exact norm_sub_rev _ _

def ceilingV (bg : Background) {err : ℝ} (h : 0 < err) :=
  speedLimit (qChoice bg err h).K bg.M bg.H bg.E

lemma cvel_eq (a : PrefixOK P ch C₀) (m : Matches bg A A.n) :
    P.Cvel = ceilingV bg h₀ := by
  rw [Cvel,a.choice,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1]
  rfl

lemma angle_sqrt (cut : 2 ≤ C₀) (h : P.N ^ (-P.q.c) ≤ P.G.Q e) :
    Real.sqrt (P.G.θ e) ≤ Real.sqrt C₀ * Real.exp (P.penalty C₀ e / 2) := by
  refine (Real.sqrt_le_sqrt (P.angle_price cut h)).trans_eq ?_
  rw [Real.sqrt_mul (by linarith : 0 ≤ C₀), Real.sqrt_eq_rpow (Real.exp _),←Real.exp_mul]
  congr 2
  ring

lemma individual (cut : 2 ≤ C₀) (st : P.Stopped) (li : P.light) (ht : t ∈ P.P.J)
    (hw : P.N ^ (7/10:ℝ) < P.G.w e) {i : Fin A.n} (hi : e.touch i) :
    ‖P.P.V i t‖ ≤ P.Cvel + Real.sqrt C₀ * Real.exp (P.penalty C₀ e / 2) := by
  rcases P.spike st li i with h|⟨f,hit,hd,hq,_,hh⟩
  · exact (h _ ht).trans (le_add_of_nonneg_right (by positivity))
  have he : e = f := by
    by_contra hn
    have ha : f.Adj e := Edge.adj_iff.mpr ⟨Ne.symm hn,i,hit,hi⟩
    have hsmall := P.neighbor_light st hd hn ha.2
    have hstar : P.L.lamStar ≤ 7/10 := by
      have h := P.L.hlamStar_lt
      norm_num at h
      linarith
    exact hw.not_ge (hsmall.trans (Real.rpow_le_rpow_of_exponent_le P.one hstar))
  subst f
  exact (hh _ ht).2.1.trans (add_le_add le_rfl (angle_sqrt cut hq))

def stepV (bg : Background) {err : ℝ} (h : 0 < err) (C₀ : ℝ) :=
  3 + 2*ceilingV bg h + 2*Real.sqrt C₀

lemma peak (a : PrefixOK P ch C₀) (m : Matches bg A A.n)
    (cut : 2 ≤ C₀) (li : P.light) (ht : max t 0 ∈ P.P.J)
    (good : P.G.w e ≤ P.N ^ (7/10:ℝ) → t ∉ P.speedBad e) :
    1 + ‖P.P.v e.l e.r (max t 0)‖ ≤
      stepV bg h₀ C₀ * Real.exp (P.penalty C₀ e / 2) := by
  have hy := Real.one_le_exp_iff.mpr (div_nonneg (P.penalty_nn C₀ e) (show (0:ℝ) ≤ 2 by norm_num))
  have hg := le_mul_of_one_le_right (show 0 ≤ 3 + 2*P.Cvel by linarith [P.big_vel]) hy
  rw [stepV,←cvel_eq a m,add_mul]
  rcases le_or_gt (P.G.w e) (P.N ^ (7/10:ℝ)) with h|h
  · have hu : ‖P.P.v e.l e.r (max t 0)‖ ≤ 2 * P.Cvel + 2 := not_lt.mp (good h)
    have : 0 ≤ 2 * Real.sqrt C₀ * Real.exp (P.penalty C₀ e / 2) := by positivity
    linarith
  have hl := individual cut a.stop li ht h (i:=e.l) (Or.inl rfl)
  have hr := individual cut a.stop li ht h (i:=e.r) (Or.inr rfl)
  have hn : ‖P.P.v e.l e.r (max t 0)‖ ≤
      ‖P.P.V e.l (max t 0)‖ + ‖P.P.V e.r (max t 0)‖ := norm_sub_le _ _
  linarith

end
end NewtonI.Tree

