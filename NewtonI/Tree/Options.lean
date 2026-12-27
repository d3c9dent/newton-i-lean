import NewtonI.Tree.DepthApply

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
variable {e : Edge A.n} {t : ℝ} {u₀ : Signal} {ν : Price}
  {k j₀ z : ℝ} {b : ℝ}
open NewtonI.Descent
variable {q₀ p₀ δ N m M : ℝ}

/-- One fixed edge may use its normalized law or the deep replacement.
The price for either alternative still leaves the global N⁻¹ per edge. -/
inductive Special
| binary
| depth (upper : ℝ)

def Special.price (j : Special) (A : Cover.Family) (bg : Background) (a δ : ℝ) : Price :=
  match j with
  | binary => tinyPrice A a
  | depth q => depthPrice bg A.n q δ

def Special.cost (j : Special) (A : Cover.Family) (bg : Background) (a δ : ℝ) : ℝ :=
  match j with
  | binary => (A.n:ℝ)⁻¹ * tinyCoeff A a
  | depth _ => depthCoeff bg * (A.n:ℝ)^(-1-δ)

def Special.At (j : Special) (P : Trial A) (s : P.Stopped) (q : Branch H)
    (i : Ed q) (δ : ℝ) (u : Signal) : Prop :=
  match j with
  | binary => P.P.tiny (physicalEdge P q i) ∧ u = normSignal P q i
  | depth r => i.val ∈ q.order.forest.edgeSet ∧
      ∃ h : DepthBand P (physicalEdge P q i) r δ, u = newSignal P s h.deep

variable {opt : Special}

lemma special_mass {s : P.Stopped} (h : opt.At P s q i δ u₀) (ha : 0 < a) (bg : Background) :
    volume.withDensity (opt.price A bg a δ).bill univ ≤ ENNReal.ofReal (opt.cost A bg a δ) := by
  cases opt with
  | binary => exact tiny_mass P ha
  | depth r =>
    obtain ⟨_,d,_⟩ := h
    exact depth_mass bg P.one ((P.G.QQ _).trans_le d.high) d.positive

lemma special_settles (c : Scheme bg h₀ p q x d) (b : Ready P ch Mp C₀ p l (pad q v) t₀)
    (r : P.traceSize) (li : P.light) (m : Matches bg A A.n)
    (o : Orientation q) (use : Set (Ed q)) (back : P.P.a.a = a)
    (h : opt.At P b.stop q i δ u₀) :
    Settles (x:=x) o use v (lay p l q v t₀) (rad H d) P K i
      (opt.price A bg a δ) u₀ := by
  cases opt with
  | binary =>
    obtain ⟨hi,rfl⟩ := h
    exact settles_tiny c b r li o use hi back
  | depth r =>
    obtain ⟨k,h,rfl⟩ := h
    exact settles_depth c b m o use h k

def swapPrice (Q : Trial A) (ch : FixedChoice bg err h₀) (a d : ℝ) (q : Branch H)
    (tag : Set (Ed q)) (i : Ed q) (opt : Special) (e : Ed q) :=
  if e = i then opt.price A bg a (df bg err) else defaultPrices Q ch a d q tag e

def AlternateTree (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ G B : ℝ)
    (p : PinLedger.Plan H) (l : List (Move H.verts)) (w : FixedLabels p)
    (o : Orientation q) (x : H.verts) (use tag : Set (Ed q)) (anchors : Times q → H.verts → ℝ)
    (a d : ℝ) (R : Set (Sample A.n × Times q))
    (f : Sample A.n × Times q → ℝ≥0∞) (g : TreeVolume.Config (Ed q) → ℝ≥0∞)
    (i : Ed q) (opt : Special) (U : Sample A.n → Ed q → Signal) :=
  ∀ y v, (y,v) ∈ R → ∃ P : Trial A, P.P.x = y ∧
    ∃ b : Observed P ch Mp C₀ G B p l w o x use v (anchors v) a d (f (y,v)) g,
      ValidTag q P use tag ∧ opt.At P b.ready.stop q i (df bg err) (U y i) ∧
      ∀ e, e ≠ i → U y e = treeSignal P q e

theorem alternative_volume (c : Scheme bg h₀ p q x d) (s : Calibrated ch Mp C₀ a A.n)
    (m : Matches bg A A.n) (mr : MeasurableSet R) (mp : Measurable f) (mg : Measurable g)
    (rep : Records Q bg p w)
    (live : AlternateTree ch Mp C₀ G B p l w o x use tag anchors a d R f g i opt U) :
    pay (A:=A) U R f ≤ volumeBound A bg ch Mp C₀ q (office A bg ch a d)
      (swapPrice Q ch a d q tag i opt) g := by
  refine invest (G:=G) (B:=B) (l:=l) (w:=w) (use:=use) (anchors:=anchors)
    (a:=a) (o:=o) c s.toEquipped m Q.P.size s.cut s.speed mr mp mg ?_
  intro y v hv
  obtain ⟨P,hy,b,h,z,eq⟩ := live y v hv
  refine ⟨P,hy,b,?_⟩
  intro e
  have li := observe_light s.speed b.ready.toPrefixOK
  rw [swapPrice]
  by_cases he : e = i
  · subst e
    rw [ite_eq_left rfl]
    exact special_settles c b.ready (b.ready.word b.ready.toPrefixOK s.toTuned m).tl
      li m o use b.back z
  rw [ite_eq_right he,eq e he]
  exact settles c b.toSceneData s.toEquipped m li o h (b.slow e)
    (F:=priceData A bg ch a) b.back rfl rep

end
end NewtonI.Tree
