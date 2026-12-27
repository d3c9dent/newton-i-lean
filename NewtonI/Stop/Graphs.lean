import NewtonI.Stop.Loops
import NewtonI.Stop.Local

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Stop
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp : ℕ} {i j : Fin A.n} {e f : Edge A.n} {s t u : ℝ}

open Pair Weights Passage FirstEquality
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {R : X → Trial A}
  {q : Settings} {α₀ : Arc.Parameters} {τ : X → ℝ}

lemma Detect.through {r : X → ℝ → ℕ → Prop} (n : ℕ)
    (h : ∀ i ≤ n, Detect (fun x t => r x t i)) :
    Detect (fun x t => ∀ i ≤ n, r x t i) :=
  (Detect.each (r:=r) (Finset.range (n+1)) (fun i m => h i
    (Nat.le_of_lt_succ (Finset.mem_range.mp m)))).congr fun _ _ => by simp

lemma Detect.below {r : X → ℝ → ℕ → Prop} (n : ℕ)
    (h : ∀ i < n, Detect (fun x t => r x t i)) :
    Detect (fun x t => ∀ i < n, r x t i) :=
  (Detect.each (r:=r) (Finset.range n) (fun i m => h i
    (Finset.mem_range.mp m))).congr fun _ _ => by simp

namespace Known
variable (b : Known R q α₀)
include b
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

lemma rank (p : Ranks) (c B : ℝ) :
    Detect (fun x t => ((R x).earlier t).rankClear p c B) := by
  change Detect (fun x t => ∀ j ≤ p.r, ((R x).earlier t).rankZ p c B j <
    (A.n:ℝ) ^ rankThreshold p.K p.δ j)
  refine Detect.through p.r (fun j _ => Detect.lt (fun x => (R x).c_rankZ p c B j)
    (fun _ => continuous_const) ?_ (fun _ => measurable_const))
  exact fun t => (b.earlier (measurable_const (a:=t))).rankValue p c B j

lemma starControl (p : Ranks) (c B α ξ : ℝ) :
    Detect (fun x t => ((R x).earlier t).starClear p c B α ξ) := by
  change Detect (fun x t => ∀ e, (R x).P.tiny e →
    ((R x).earlier t).starZ p c B α e < (A.n:ℝ)^ξ * ((R x).earlier t).G.w e)
  refine Detect.all fun e => Detect.imp (b.tiny e) (Detect.lt
    (fun x => (R x).c_starZ p c B α e) (fun x => continuous_const.mul ((R x).c_weight e))
    (fun t => (b.earlier (measurable_const (a:=t))).stars p c B α e)
    (fun t => (measurable_const (a:=(A.n:ℝ)^ξ)).mul ((b.earlier (measurable_const (a:=t))).weight e)))

lemma noPin (bg : Physical.Background) : Detect (fun x t => NoPin ((R x).earlier t) bg) := by
  unfold NoPin
  exact Detect.through _ (fun i _ => Detect.below _ (fun j _ => b.cycle _ _ _))

lemma noGraph (ch : FixedChoice bg err h₀) :
    Detect (fun x t => NoGraph ((R x).earlier t) ch) := by
  have a : Detect (fun x t => ∀ i ≤ Gcut bg, ∀ e, ¬ IntervalHit ((R x).earlier t) (pinParam bg i) e) :=
    Detect.through _ (fun i _ => Detect.all fun e => b.scan (pinParam bg i) e)
  let p := Physical.ranks bg err h₀
  refine (b.locals.and (a.and ((b.cycle (kCyc bg) (aCyc bg) (bCyc bg)).and
    ((b.noPin bg).and ((b.rank p ch.c ch.B).and
      (b.starControl p ch.c ch.B (alpha bg) (xi bg err))))))).congr ?_
  intro x t
  exact ⟨fun ⟨j,l,g,p,r,s⟩ => ⟨j,l,g,p,r,s⟩,fun ⟨j,l,g,p,r,s⟩ => ⟨j,l,g,p,r,s⟩⟩
end Known

end
end NewtonI.Stop
