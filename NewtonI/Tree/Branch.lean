import NewtonI.Restore.Paper
import CoulombR3.Section3.VolumeOriented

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

/-- Geometric use of the sister library's range. The two rank cuts are
constant for the whole admissible interval of rank exponents. -/
def scaleRange (bg : Background) {err : ℝ} (h : 0 < err) : CoulombR3.Section3.Coordinates.Range where
  K := (Kstar bg)
  δ := 1/20
  δ' := 3/40
  α := alpha bg
  ζ := zeta bg
  β := beta bg err
  γ := gamma bg err
  C := (C1choice bg)
  c := cf bg err
  p := pinTop bg
  hk := (Kstar_ge bg)
  hd := by norm_num
  hd' := by norm_num
  hu := by norm_num
  ha := alpha_pos bg
  hz := le_rfl
  hu' := zeta_small bg
  hβ := beta_pos bg h
  hβγ := half_lt_self (gamma_pos bg h)
  hγ := by linarith only [four_gamma bg h,eps_small bg h]
  hC := (C1choice_pos bg)
  hc := cf_pos bg h
  hα := nuPin_lt_alpha bg
  ar := alpha_R bg

def branch (p : PinLedger.Plan H) (l : List (Replay.Move H.verts)) : Branch H :=
  ⟨⟨⟨l,none,[]⟩,p.M,p.z⟩,p.L⟩

structure Frame (p : PinLedger.Plan H) (q : Branch H) : Prop where
  forest : q.order.forest = p.U
  pair : q.order.R = p.M
  root : q.order.z = p.z
  tree : q.tree = Restore.spanning p

lemma omission (a : Script P bg p l) : (branch p l).order.π.omitted = p.L.toFinset := by
  simp [branch,CoulombR3.Section3.Coordinates.Plan.omitted,
    CoulombR3.Section3.Coordinates.Plan.core, a.covered,show covered ([] : List (Move H.verts)) = ∅ from rfl]

lemma frame (a : Script P bg p l) : Frame p (branch p l) :=
  ⟨forest_eq _ (omission a),rfl,rfl,rfl⟩

lemma sound (h : 0 < err) (a : Script P bg p l) :
    (branch p l).order.Sound (scaleRange bg h) := by
  have f := frame a
  obtain ⟨s,o,t⟩ := NewtonI.Coordinates.support a.valid
  obtain ⟨_,_,_,mt,_,_,sub,ac,_,ass,_⟩ := a.valid
  refine ⟨by rwa [f.forest],by rwa [f.forest,f.root],by rwa [f.forest,f.pair],mt,
    ⟨?_,?_,?_,?_,?_⟩⟩
  · rw [omission a]; exact o
  · intro e he; cases he
  · rw [omission a]; exact s
  · rw [omission a]; exact t
  exact a.short.trans (step_budget a.valid)

lemma Frame.below (f : Frame p q) : q.order.forest ≤ q.tree :=
  by rw [f.forest,f.tree]; exact survive .. 
lemma Frame.within (f : Frame p q) : q.tree ≤ H.coe :=
  by rw [f.tree]; exact restoreBridges_le ..
lemma Frame.isTree (f : Frame p q) (a : p.Valid bg P) : q.tree.IsTree :=
  by rw [f.tree]; exact a.2.2.2.2.2.2.2.2.1

lemma Frame.parent (f : Frame p q) :
    (gaugeAt p l u t₀).parent = q.order.blank.parent := by
  rw [Order.blank,f.forest,f.pair,f.root]; rfl
end
end NewtonI.Tree


