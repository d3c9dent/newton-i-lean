import NewtonI.Speed.Link

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}

def routeCost (bg : Background) : ℕ → ℝ
  | 0 => amp bg * 8
  | k+1 => amp bg * (2*(routeCost bg k + axle bg) + 8)

lemma route_nn (bg : Background) (k : ℕ) : 0 ≤ routeCost bg k := by
  have := zero_le_one.trans (amp_one bg)
  have := axle_nn bg
  induction k <;> rw [routeCost] <;> positivity

lemma route_mono (bg : Background) : Monotone (routeCost bg) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [routeCost]
  refine le_trans ?_ (le_mul_of_one_le_left (by linarith only [route_nn bg n,axle_nn bg]) (amp_one bg)) <;>
    linarith only [route_nn bg n,axle_nn bg]

variable (link : Linked P Q W tm b b' z₀)
include link

lemma Linked.through (fix : ∀ y, y ≠ v → b y = b' y)
    (ne : u ≠ v) (dp : height t u ≤ height t v) (hs : s ∈ P.commonSet Q) :
    mismatch P Q t u s ≤ routeCost bg (height t u) * W := by
  induction u using WellFounded.induction (measure (height t)).wf generalizing s with
  | h u ih =>
    by_cases e : u = t.entry
    · subst u
      have q := link.viewQ.born
      have a := link.viewQ.start
      rw [←epoch_same tm link.times] at q a
      refine (link.go (common link.viewP.born q) hs).trans_eq ?_
      simp only [mismatch,←link.viewP.start,←a,sub_self,norm_zero,mul_zero,zero_add,
        height,dist_self,routeCost,mul_assoc]
    have d : 0 < height t u := Nat.pos_of_ne_zero fun a =>
      e (t.twigs.connected.dist_eq_zero_iff.mp a).symm
    let y := prev t u d
    have m : height t y + 1 = height t u := (treeParent_spec _ t.twigs t.entry u d).2
    have f : height t y < height t v := by omega
    have i := ih y (show height t y < height t u by omega)
      (fun h => f.ne (congrArg (height t) h)) f.le (link.sync d)
    refine (link.go (link.sync d) hs).trans ?_
    rw [←m,routeCost,mul_assoc,add_mul,mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left
        ((link.enter d (fix u ne)).trans (add_le_add i le_rfl)) (by norm_num)) le_rfl)
      (zero_le_one.trans (amp_one _))


end
end NewtonI.Speed

