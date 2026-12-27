import NewtonI.Tree.Oriented
import NewtonI.Descent.Chart
import CoulombR3.Section3.VolumeBundle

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

def Permitted (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ G B : ℝ)
    (p : PinLedger.Plan H) (l : List (Move H.verts)) (w : FixedLabels p)
    (q : Branch H) (o : Orientation q) (x : H.verts) (use : Set (Ed q))
    (anchors : Times q → H.verts → ℝ) (d : ℝ)
    (R : Set (CoulombR3.Section2.Particles.State A.n × Times q))
    (f : CoulombR3.Section2.Particles.State A.n × Times q → ℝ≥0∞)
    (g : TreeVolume.Config (Ed q) → ℝ≥0∞) :=
  ∀ y v, (y,v) ∈ R → ∃ P : Trial A, P.P.x = y ∧
    SceneData P ch Mp C₀ G B p l q v (anchors v) w ∧ anchorsFit o use v (lay p l q v (anchors v)) ∧
    ∀ z, MatchesPins o x use v (lay p l q v (anchors v)) (rad H d) P z → f (y,v) ≤ g (pack v z)

lemma fibre (c : Scheme bg h₀ p q x d) (h : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (live : Permitted ch Mp C₀ G B p l w q o x use anchors d R f g) (v : Times q) :
    (∫⁻ y, R.indicator f (y,v) ∂Descent.samples A.D.B (Fin A.n)) ≤
      Descent.cap A.D.B ^ Fintype.card H.verts * (spreadLoss bg Mp ch.B * localI g v) := by
  have p₀ : Measurable (fun y => R.indicator f (y,v)) :=
    (mp.indicator mr).comp (measurable_id.prodMk measurable_const)
  apply Descent.exterior A.D.B H.verts p₀
  intro y
  let j := fun z : Phases H.verts => (fill y z,v)
  have jm : Measurable j := (fill_smooth y).continuous.measurable.prodMk measurable_const
  have hh := jm mr
  have pg : Measurable (fun z => g (pack v z)) :=
    mg.comp (pack_measurable.comp (measurable_const.prodMk measurable_id))
  have eq : (fun z : Phases H.verts => R.indicator f (fill y z,v)) =
      (j ⁻¹' R).indicator (fun z => f (j z)) := by
    funext z; exact (Set.indicator_comp_right j).symm
  rw [eq,lintegral_indicator hh]

  exact oriented (a₀:=y) (w:=w) (l:=l) (v:=v) (t₀:=anchors v) (o:=o) (use:=use)
    (G:=G) (B:=B) c h m hh (mp.comp jm) pg (fun z hz => live (fill y z) _ hz)

def densityLoss (A : Cover.Family) (H : Full A.n) (bg : Background) (Mp : ℕ) (B : ℝ) :=
  Descent.cap A.D.B ^ Fintype.card H.verts * spreadLoss bg Mp B

lemma bundle (c : Scheme bg h₀ p q x d) (h : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (live : Permitted ch Mp C₀ G B p l w q o x use anchors d R f g) :
    (∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂volume ∂Descent.samples A.D.B (Fin A.n)) ≤
      densityLoss A H bg Mp ch.B * integrate (fun _ => volume) g := by
  have hg : Measurable (localI (q:=q) g) :=
    (mg.comp pack_measurable).lintegral_prod_right'
  have hh : (∫⁻ y, ∫⁻ t, R.indicator f (y,t) ∂volume ∂Descent.samples A.D.B (Fin A.n)) =
      ∫⁻ t, ∫⁻ y, R.indicator f (y,t) ∂Descent.samples A.D.B (Fin A.n) :=
    lintegral_lintegral_swap (f:=fun y t => R.indicator f (y,t)) (mp.indicator mr).aemeasurable
  unfold localI at hg
  unfold integrate densityLoss
  rw [hh,split_pins mg,← lintegral_const_mul _ hg]
  exact lintegral_mono fun v => (fibre c h m mr mp mg live v).trans_eq (mul_assoc _ _ _).symm
end
end NewtonI.Tree
