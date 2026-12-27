import NewtonI.Tree.Variants
import NewtonI.Coordinates.Admit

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
open scoped NewtonI.Descent
variable {R : Set (CoulombR3.Section2.Particles.State A.n × Times q)}
  {f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞}
  {g : TreeVolume.Config (Ed q) → ℝ≥0∞}
  {anchors : Times q → H.verts → ℝ} {K : ℝ≥0∞}
  {ρ : Ed q → RoughPin → ℝ≥0∞}
variable {σ : Ed q → RoughPin → ℝ≥0∞}
  {U : Sample A.n → Ed q → Signal} {Z : ℝ≥0∞}

def weightAt (o : Orientation q) (σ : Ed q → RoughPin → ℝ≥0∞)
    (a : Sample A.n × Times q) := ∏ e, σ e (atPin o e a)

lemma weight_meas (n : 0 < A.n) (o : Orientation q) (m : ∀ e, Measurable (σ e)) :
    Measurable (weightAt o σ) :=
  Finset.measurable_prod _ fun e _ => (m e).comp (atPin_meas n o e)

def pay (U : Sample A.n → Ed q → Signal) (R : Set (Sample A.n × Times q))
    (f : Sample A.n × Times q → ℝ≥0∞) :=
  ∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂Measure.pi (fun e => (U y e).law)
    ∂Descent.samples A.D.B (Fin A.n)

lemma dominate (n : 0 < A.n) (mr : MeasurableSet R) (mp : Measurable f)
    (ms : ∀ e, Measurable (σ e))
    (bd : ∀ y t, (y,t) ∈ R → (∏ e, (U y e).rate (t e)) ≤ Z * weightAt o σ (y,t)) :
    pay (A:=A) U R f ≤
      Z * ∫⁻ y, ∫⁻ t, R.indicator (weightAt o σ * f) (y,t)
        ∂volume ∂Descent.samples A.D.B (Fin A.n) := by
  have m := ((weight_meas n o ms).mul mp).indicator mr
  rw [← lintegral_const_mul _ m.lintegral_prod_right']
  apply lintegral_mono
  intro y
  have mf : Measurable (fun t => R.indicator f (y,t)) :=
    (mp.indicator mr).comp (measurable_const.prodMk measurable_id)
  have mw : Measurable (fun t => R.indicator (weightAt o σ * f) (y,t)) :=
    m.comp (measurable_const.prodMk measurable_id)
  dsimp only
  rw [signal_integral (U y) mf, ← lintegral_const_mul _ mw]
  apply lintegral_mono
  intro t
  dsimp only
  by_cases a : (y,t) ∈ R
  · rw [indicator_of_mem a,indicator_of_mem a, Pi.mul_apply,←mul_assoc]
    exact mul_le_mul_left (bd y t a) _
  rw [indicator_of_notMem a,indicator_of_notMem a,mul_zero,mul_zero]

def Priced (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ G B : ℝ)
    (p : PinLedger.Plan H) (l : List (Move H.verts)) (w : FixedLabels p)
    (q : Branch H) (o : Orientation q) (x : H.verts) (use : Set (Ed q))
    (anchors : Times q → H.verts → ℝ) (d : ℝ)
    (R : Set (Sample A.n × Times q)) (f : Sample A.n × Times q → ℝ≥0∞)
    (g : TreeVolume.Config (Ed q) → ℝ≥0∞)
    (σ ρ : Ed q → RoughPin → ℝ≥0∞) (K Z : ℝ≥0∞)
    (U : Sample A.n → Ed q → Signal) :=
  ∀ y v, (y,v) ∈ R → ∃ P : Trial A, P.P.x = y ∧
    SceneData P ch Mp C₀ G B p l q v (anchors v) w ∧ anchorsFit o use v (lay p l q v (anchors v)) ∧
    (∏ e, (U y e).rate (v e)) ≤ Z * ∏ e, σ e (v e, actual o v P e) ∧
    ∀ z, MatchesPins o x use v (lay p l q v (anchors v)) (rad H d) P z →
      f (y,v) ≤ g (pack v z) ∧
      ∀ e, σ e (v e, actual o v P e) ≤ charge q K e * ρ e (v e,z.1 e)

lemma weight_real (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (o : Orientation q) (σ : Ed q → RoughPin → ℝ≥0∞) :
    weightAt o σ (P.P.x,v) = ∏ e, σ e (v e,actual o v P e) := by
  exact Finset.prod_congr rfl fun e _ => congrArg (σ e) (atPin_real a c o e)

theorem tree_invest (c : Scheme bg h₀ p q x d) (h : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (n : 0 < A.n)
    (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (ms : ∀ e, Measurable (σ e)) (md : ∀ e, Measurable (ρ e)) (fin : ∀ e y, ρ e y ≠ ⊤)
    (live : Priced ch Mp C₀ G B p l w q o x use anchors d R f g σ ρ K Z U) :
    pay (A:=A) U R f ≤ Z * (densityLoss A H bg Mp ch.B *
      (expense q K * integrate (pinLaw ρ) g)) := by
  have bd : ∀ y t, (y,t) ∈ R → (∏ e, (U y e).rate (t e)) ≤ Z * weightAt o σ (y,t) := by
    intro y t ht
    obtain ⟨P,rfl,a,_,u,_⟩ := live y t ht
    rwa [weight_real c.toFrame a.ready]
  apply (dominate n mr mp ms bd).trans
  rw [← integrate_eq md fin mg]
  refine mul_le_mul_right ?_ Z
  apply bundle (G:=G) (B:=B) (l:=l) (w:=w) (use:=use) (anchors:=anchors) (o:=o) c h m mr
    ((weight_meas n o ms).mul mp) (measurable_const.mul (charged md mg))
  intro y t ht
  obtain ⟨P,rfl,a,b,_,u⟩ := live y t ht
  refine ⟨P,rfl,a,b,?_⟩
  intro z hz
  obtain ⟨le,pr⟩ := u z hz
  have d₀ := Finset.prod_le_prod (s:=Finset.univ) (fun e _ => pr e)
  rw [Finset.prod_mul_distrib,charges] at d₀
  unfold chargePins
  simp only [Pi.mul_apply,weight_real c.toFrame a.ready,←mul_assoc]
  exact mul_le_mul' d₀ le

end
end NewtonI.Tree

