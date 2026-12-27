import NewtonI.Stop.Readings
import NewtonI.Stop.Trip
import NewtonI.Stop.Windows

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

variable (b : Known R q α₀)
namespace Known
include b

attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

lemma scan (L : LocalTestParams) (e : Edge A.n) :
    Trip (fun x t => IntervalHit ((R x).earlier t) L e) := by
  let J := Icc (-α₀.a) A.T
  have le : -α₀.a ≤ A.T := by linarith [α₀.back,A.D.B.hT]
  let K := fun x (t l r : ℝ) =>
    l ≤ r ∧ r - l ≤ (A.n:ℝ)^(-L.nu) ∧
    (A.n:ℝ)^(-(1/3:ℝ)+L.nu) ≤ (R x).G.Q e ∧
    (A.n:ℝ)^(1-4*L.chi) * (R x).G.Q e^2 ≤
      (((R x).earlier t).G.μ e).real (Icc l r) ∧
    (A.n:ℝ)^(-10*L.chi) ≤ ((R x).earlier t).G.totalD e (Icc l r)
  have k : Trip (fun x (p : (ℝ × ℝ) × ℝ) => K x p.1.1 p.1.2 p.2) := by
    unfold K
    refine Trip.and (Trip.le (fun _ => continuous_fst.snd) (fun _ => continuous_snd)
        (fun _ => measurable_const) (fun _ => measurable_const)) ?_
    refine Trip.and (Trip.le (fun _ => continuous_snd.sub continuous_fst.snd)
        (fun _ => continuous_const) (fun _ => measurable_const) (fun _ => measurable_const)) ?_
    refine Trip.and (Trip.fixed (measurableSet_le measurable_const (b.scale e))) ?_
    refine Trip.and (Trip.le (fun _ => continuous_const) (fun x => windowM (R x) e
      continuous_fst.snd continuous_snd continuous_fst.fst) ?_ ?_)
      (Trip.le (fun _ => continuous_const) (fun x => windowD (R x) e
        continuous_fst.snd continuous_snd continuous_fst.fst) (fun _ => measurable_const) ?_)
    · exact fun _ => (measurable_const (a:=(A.n:ℝ)^(1-4*L.chi))).mul ((b.scale e).pow_const 2)
    · exact fun y => (b.earlier (measurable_const (a:=y.1.1))).omega e
        (Section.fixed (show MeasurableSet (Icc y.1.2 y.2) from measurableSet_Icc))
    · exact fun y => (b.earlier (measurable_const (a:=y.1.1))).total e
        (Section.fixed (show MeasurableSet (Icc y.1.2 y.2) from measurableSet_Icc))
  have w := Trip.interval (r:=fun x t l => ∃ r ∈ J, K x t l r) le
    (Trip.interval (r:=fun x (p : ℝ × ℝ) r => K x p.1 p.2 r) le k)
  apply w.congr
  intro x t
  have d : ((R x).earlier t).P.a = α₀ := b.params x
  unfold IntervalHit
  rw [d]
  exact ⟨fun ⟨l,hl,r,hr,u,v⟩ => ⟨l,r,hl.1,u,hr.2,v⟩,
    fun ⟨l,r,a,u,c,v⟩ => ⟨l,⟨a,u.trans c⟩,r,⟨a.trans u,c⟩,u,v⟩⟩
end Known

end
end NewtonI.Stop
