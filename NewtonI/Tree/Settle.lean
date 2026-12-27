import NewtonI.Tree.Price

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

lemma settles_slow (c : Scheme bg h₀ p q x d) (b : Ready P ch Mp C₀ p l (pad q v) t₀)
    (r : P.traceSize) (li : P.light) (o : Orientation q) (use : Set (Ed q))
    (h : P.G.fuse P.L (physicalEdge P q i)) (back : P.P.a.a = a) :
    Settles (x:=x) o use v (lay p l q v t₀) (rad H d) P K i
      (distinguishedPrice A bg a) (treeSignal P q i) := by
  have e := nu_eq b.toPrefixOK
  have w := slow_rate b.stop h (edge_horizon c.toFrame b i)
  rw [e] at w
  refine ⟨w.trans (le_mul_of_one_le_left bot_le (toll_ge _)),?_⟩
  intro z hz
  have keep := distinguished_kept c b o h
  have ok := in_slow_box c.toFrame b r li o i h use
  rw [e,back] at ok
  rw [TreeVolume.charge,ite_eq_right keep,mul_one,hz.kept i (not_not.mp keep)]
  dsimp only [distinguishedPrice,slowPin]
  split
  · exact le_rfl
  next hn => exact (hn ok).elim

lemma settles_free (c : Scheme bg h₀ p q x d)
    (b : SceneData P ch Mp C₀ G B p l q v t₀ w) (s : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (li : P.light)
    (o : Orientation q) (h : ¬ (i.val ∈ q.order.R.edgeSet ∧ i ∉ use))
    (sp : lost q i → v i ∉ P.speedBad (physicalEdge P q i)) (back : P.P.a.a = F.a)
    (data : F = priceData A bg ch F.a) (rep : Records Q bg p w) :
    Settles (x:=x) o use v (lay p l q v t₀) (rad H d) P (bridgePrice F (capD A) d) i
      (ordinaryPrice Q F q d i) (treeSignal P q i) := by
  have tr := (b.ready.word b.ready.toPrefixOK s.toTuned m).tl
  have he : Timing.key (physicalEdge P q i) ∈ H.edgeSet := by
    rw [key_edge P o]
    exact embed_mem_edgeSet (edgeSet_mono c.within i.property)
  have ht := edge_horizon c.toFrame b.ready i
  refine ⟨ordinary_rate c.toFrame b.ready m tr li o i back data
    (D:=bonus Q (physicalEdge P q i))
    (fun h₀ => bonus_le b.ready b.records rep he ⟨h₀,ht.2.trans P.P.duration⟩),?_⟩
  intro z hz
  dsimp only [ordinaryPrice,TreeVolume.charge]
  by_cases g : lost q i
  · rw [ite_eq_left g,ite_eq_left g,mul_assoc]
    exact mul_le_mul_right (price_bridge c b.ready s m o li g (sp g)
      (back.symm ▸ data) Q (hz.free i g)) _
  rw [ite_eq_right g,ite_eq_right g,mul_one,hz.kept i (not_not.mp g),pinData,ite_eq_right h]

def ValidTag (q : Branch H) (P : Trial A) (use tag : Set (Ed q)) : Prop :=
  (∀ i : Ed q, i.val ∈ q.order.R.edgeSet → i ∉ use → i ∈ tag) ∧
  ∀ i ∈ tag, P.G.fuse P.L (physicalEdge P q i)

lemma tag_default (c : Frame p q) (b : Ready P ch Mp C₀ p l (pad q v) t₀)
    (o : Orientation q) (use : Set (Ed q)) :
    ValidTag q P use {i | i.val ∈ q.order.R.edgeSet ∧ i ∉ use} :=
  ⟨fun _ h k => ⟨h,k⟩,fun _ h => paired_fuse c b o h.1⟩

lemma settles (c : Scheme bg h₀ p q x d)
    (b : SceneData P ch Mp C₀ G B p l q v t₀ w) (s : Restore.Equipped bg ch Mp C₀ A.n)
    (m : Matches bg A A.n) (li : P.light)
    (o : Orientation q) (h : ValidTag q P use tag)
    (sp : lost q i → v i ∉ P.speedBad (physicalEdge P q i)) (back : P.P.a.a = F.a)
    (data : F = priceData A bg ch F.a) (rep : Records Q bg p w) :
    Settles (x:=x) o use v (lay p l q v t₀) (rad H d) P (bridgePrice F (capD A) d) i
      (planPrice Q bg F q d tag i) (treeSignal P q i) := by
  rw [planPrice]
  split
  · exact settles_slow c b.ready (b.ready.word b.ready.toPrefixOK s.toTuned m).tl li o use
      (h.2 _ ‹_›) back
  next n => exact settles_free c b s m li o (fun g => n (h.1 _ g.1 g.2)) sp back data rep

end
end NewtonI.Tree


