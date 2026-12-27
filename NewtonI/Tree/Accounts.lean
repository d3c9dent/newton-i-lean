import NewtonI.Tree.Settle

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
open PriceData
variable {tag : Set (Ed q)} {a : ℝ} {F : PriceData} {i : Ed q}
  {π : Ed q → Price} {z' : Phases (Ed q) × PhasePoint}

structure Observed (P : Trial A) (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ G B : ℝ)
    (p : PinLedger.Plan H) (l : List (Move H.verts)) (w : FixedLabels p)
    (o : Orientation q) (x : H.verts) (use : Set (Ed q)) (v : Times q) (t₀ : H.verts → ℝ)
    (a d : ℝ) (f : ℝ≥0∞) (g : TreeVolume.Config (Ed q) → ℝ≥0∞) : Prop
    extends SceneData P ch Mp C₀ G B p l q v t₀ w where
  back : P.P.a.a = a
  correct : anchorsFit o use v (lay p l q v t₀)
  slow : ∀ i, lost q i → v i ∉ P.speedBad (physicalEdge P q i)
  dominates : ∀ z, MatchesPins o x use v (lay p l q v t₀) (rad H d) P z → f ≤ g (pack v z)

lemma observe_light (h : Occupation.Light (qChoice bg err h₀) A.n)
    (a : PrefixOK P ch C₀) : P.light := by rw [Trial.light,a.choice]; exact h

lemma prod_toll (c : Frame p q) (b : Ready P ch Mp C₀ p l (pad q v) t₀)
    (m : Matches bg A A.n) (cut : 2 ≤ C₀) (li : P.light)
    (o : Orientation q) (ok : ∀ i, lost q i → v i ∉ P.speedBad (physicalEdge P q i)) :
    (∏ i, toll (v i,actual o v P i)) ≤ ENNReal.ofReal (treePrice bg h₀ C₀ q) := by
  have h := ENNReal.ofReal_le_ofReal (velcost c b m cut li (speedOK_of_bridges c b ok) o)
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)] at h
  exact h

def laws (π : Ed q → Price) := pinLaw (fun e => (π e).bill)

def volumeBound (A : Cover.Family) (bg : Background) {err : ℝ} {h : 0 < err}
    (ch : FixedChoice bg err h) (Mp : ℕ) (C₀ : ℝ) {H : Full A.n} (q : Branch H)
    (K : ℝ≥0∞) (π : Ed q → Price) (g : TreeVolume.Config (Ed q) → ℝ≥0∞) :=
  ENNReal.ofReal (treePrice bg h C₀ q) * (densityLoss A H bg Mp ch.B *
      (expense q K * integrate (laws π) g))

theorem invest (c : Scheme bg h₀ p q x d) (s : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (n : 0 < A.n) (cut : 2 ≤ C₀)
    (li : Occupation.Light (qChoice bg err h₀) A.n)
    (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (live : ∀ y v, (y,v) ∈ R → ∃ P : Trial A, P.P.x = y ∧
      Observed P ch Mp C₀ G B p l w o x use v (anchors v) a d (f (y,v)) g ∧
      ∀ i, Settles (x:=x) o use v (lay p l q v (anchors v)) (rad H d) P K i (π i) (U y i)) :
    pay (A:=A) U R f ≤ volumeBound A bg ch Mp C₀ q K π g := by
  refine tree_invest (G:=G) (B:=B) (l:=l) (w:=w) (use:=use) (anchors:=anchors)
    (o:=o) (σ:=takeFee q π) (ρ:=fun e => (π e).bill)
    c s m n mr mp mg (fun i => measurable_const.mul (π i).source)
    (fun i => (π i).target) (fun i => (π i).fin) ?_
  intro y v hv
  obtain ⟨P,hy,b,h⟩ := live y v hv
  refine ⟨P,hy,b.toSceneData,b.correct,?_,fun z hz => ⟨b.dominates z hz,fun i => (h i).2 z hz⟩⟩
  have h₁ := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => (h i).1)
  rw [Finset.prod_mul_distrib] at h₁
  exact h₁.trans (mul_le_mul_left
    (prod_toll c.toFrame b.ready m cut (observe_light li b.ready.toPrefixOK) o b.slow) _)

end
end NewtonI.Tree
