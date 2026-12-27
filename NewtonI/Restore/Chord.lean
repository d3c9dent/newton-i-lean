import NewtonI.Restore.Pair
import CoulombR3.Section3.RestoreBook

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Restore
noncomputable section
set_option maxHeartbeats 1600000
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

def Away (P Q : Trial A) (p : PinLedger.Plan H) (u : PairId A.n → ℝ) :=
  ∀ i j : H.verts, p.U.Adj i j → ¬p.M.Adj i j →
    clock H u s(i,j) ∈ P.commonSet Q ∧ rel P Q i.val j.val (clock H u s(i,j)) = 0

lemma ends (k : i ≠ j) (U : Set (Fin A.n)) (a : i ∈ U) (b : j ∈ U)
    (h : Held P Q U Y) : Bounded P Q (P.label s(i,j)) Y := by
  intro t ht
  rcases located P k with m|m
  · rw [m.1,m.2]
    exact ⟨h i a t ht,h j b t ht⟩
  rw [m.1,m.2]
  exact ⟨h j b t ht,h i a t ht⟩

lemma pinned (ne : i ≠ j) (a : Bounded P Q (P.label s(i,j)) Y)
    (hs : s ∈ P.commonSet Q) (zero : rel P Q i j s = 0) (ht : t ∈ P.commonSet Q) :
    ‖X P Q i t-X P Q j t‖ ≤ 2*Y* |t-s| := by
  rw [← read_X P Q ne t]
  rw [← read_rel P Q ne s] at zero
  exact a.pull hs ht (rel_zero zero).1

lemma chord {I : Finset (Sym2 H.verts)} {C : ℝ} (e : H.Adj x y')
    (loop : loopSet H.coe I) (m : s(x,y') ∈ I)
    (pin : ∀ i j : H.verts, s(i,j) ∈ I.erase s(x,y') →
      clock H u s(i,j) ∈ P.commonSet Q ∧ rel P Q i.val j.val (clock H u s(i,j)) = 0)
    (h : Held P Q H.verts Y)
    (cost : (∫ t in P.commonSet Q, ∑ f ∈ I.erase s(x,y'), |t-clock H u f| *
      P.kernel Q (edgeOf P H s(x,y')) (edgeOf P H s(x,y')) t) ≤ C) :
    Small P Q x.val y'.val (2*Y*C) := by
  let J := I.erase s(x,y')
  let a := P.label s(x.val,y'.val)
  let w (t : ℝ) := ∑ f ∈ J, |t-clock H u f| * P.kernel Q a a t
  have c : ContinuousOn w (P.commonSet Q) := by
    apply continuousOn_finsetSum
    intro f _
    exact (continuousOn_id.sub continuousOn_const).abs.mul
      (P.kernel_cont Q a a (P.common_left Q) (P.common_right Q))
  have hy := (ends e.ne H.verts x.property y'.property h).nn
  have q : (∫ t in P.commonSet Q, w t) ≤ C := cost
  apply from_edge e.ne
  apply cost_from_integral
  apply le_trans _ (mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ 2*Y by positivity))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (kick_cont P Q a).norm.integrableOn_Icc
    (c.integrableOn_Icc.const_mul _) measurableSet_Icc
  intro t ht
  have r : ‖X P Q x.val t-X P Q y'.val t‖ ≤ ∑ f ∈ J, 2*Y* |t-clock H u f| := by
    refine le_trans (loop_sum loop m (fun i : H.verts => X P Q i.val t) (fun f => 2*Y* |t-clock H u f|)
      (fun _ => by positivity) ?_) (le_of_eq (Finset.sum_congr (by ext; simp [J]) (fun _ _ => rfl)))
    intro i j ij₀
    have ij : s(i,j) ∈ J := by simpa [J] using ij₀
    have z : i.val ≠ j.val := (show H.coe.Adj i j from
      loopSet_subset_edgeSet loop _ (Finset.mem_erase.mp ij).2).ne ∘ Subtype.ext
    exact pinned z (ends z H.verts i.property j.property h)
      (pin _ _ ij).1 (pin _ _ ij).2 ht
  apply (kick_cost P Q a ht).trans
  rw [show ‖Slow.x P Q a t‖ = _ from read_X P Q e.ne t]
  apply (mul_le_mul_of_nonneg_left r (P.kernel_nonneg Q a a t)).trans_eq
  unfold w
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end
end NewtonI.Restore


