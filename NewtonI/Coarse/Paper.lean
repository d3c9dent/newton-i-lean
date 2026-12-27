import NewtonI.Coarse.Tax

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse
noncomputable section
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6600
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

variable {a' : ℝ} {S : VP.NewtonSolution a' bg.T}

structure Gains (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ) (p : PinLedger.Plan H)
    (l : List (Replay.Move H.verts)) (o : Orientation q) (x : H.verts)
    (use tag : Set (Ed q)) (a d : ℝ) (tree : q.tree.IsTree) (ν : Ed q → Measure RoughPin) : Prop where
  single : ∀ (anchor : (Ed q → RoughPin) → ℝ) (E : Set (TreeVolume.Config (Ed q))),
    MeasurableSet E → AdmitsPins ch Mp C₀ p l o x use a d anchor E (OneTest bg o tree) →
      Assessment bg (fixedMass ch a) (nu bg) A.n H.edgeSet.ncard 1 (taxes tag id)
        (((Measure.pi ν).prod volume) E)
  multiple : ∀ {r M₀ : ℕ}, 1 ≤ r → ∀ (anchor : (Ed q → RoughPin) → ℝ)
    (E : Set (TreeVolume.Config (Ed q))), MeasurableSet E →
      AdmitsPins ch Mp C₀ p l o x use a d anchor E (fun P v => Several P bg tree v r M₀) →
      Assessment bg (fixedMass ch a) (nu bg) A.n H.edgeSet.ncard r (taxes tag id)
        (((Measure.pi ν).prod volume) E)
  frozen : ∀ {J : H.coe.Subgraph} (m : x ∈ J.verts), SeedTree q J →
    ∀ (b : Ed q → RoughPin) (z : PhasePoint) (s : ℝ) (E : Set (Subtype (outside J) → RoughPin)),
      SectionPins ch Mp C₀ p l o x use a d tree J b z s E →
      Assessment bg (fixedMass ch a) (nu bg) A.n H.edgeSet.ncard 1 (taxes tag (freeEdge tree x m))
        (Measure.pi (fun y : Subtype (outside J) => ν (freeEdge tree x m y)) E)

lemma Installed.gains (i : Installed ch C₀ S A.n) (cal : Calibrated ch Mp C₀ a' A.n)
    (m : Physical.Matches bg A A.n) (hu : A.D.B = S.base) (sc : Scheme bg h₀ p q x d)
    (away : Away o x) (b : PriceReady P ch Mp C₀ p l q use tag a') (Q : Trial A) :
    Gains ch Mp C₀ p l o x use tag a' d sc.isTree (Tree.laws (defaultPrices Q ch a' d q tag)) := by
  obtain ⟨_,_,w⟩ := b.atTime
  have env := i.stage cal m hu
  have law := i.pay cal m Q w.toPrefixOK b.back sc.band q tag
  have tx := count_tags sc.toFrame w b.tags
  constructor
  · intro anchor E me u
    exact assess (env.single sc away law me u) tx P.one (nu_pos bg).le
  · intro r M₀ hr anchor E me u
    exact assess (env.multiple sc away law me hr u) tx P.one (nu_pos bg).le
  · intro J hx tree b z s E u
    have t := (taxes_le_general q tag (free_inj sc.isTree away hx)).trans tx
    exact assess (env.section_bound sc away law hx tree u) t P.one (nu_pos bg).le

/-- §7.4. The physical regularity threshold and the choice of predicting system are
uniform over graphs, trials, orientation, and all three integrals. -/
theorem p_usecoarse (ch : FixedChoice bg err h₀) (Mp : ℕ) (C₀ : ℝ)
    (S : VP.NewtonSolution a' bg.T) :
    ∀ᶠ n : ℕ in atTop, Calibrated ch Mp C₀ a' n →
      ∀ {A : Cover.Family}, Physical.Matches bg A n → A.D.B = S.base →
        ∀ {H : Full A.n} {p : PinLedger.Plan H} {l : List (Replay.Move H.verts)}
          {q : Branch H} {x : H.verts} {d : ℝ} {o : Orientation q} {use tag : Set (Ed q)}
          {P : Trial A}, (sc : Scheme bg h₀ p q x d) → Away o x →
          PriceReady P ch Mp C₀ p l q use tag a' → ∀ Q : Trial A,
          Gains ch Mp C₀ p l o x use tag a' d sc.isTree (Tree.laws (defaultPrices Q ch a' d q tag)) := by
  filter_upwards [install ch C₀ S] with n h cal A m u H p l q x d o use tag P sc aw b Q
  have eq := m.1
  subst n
  exact h.some.gains cal m u sc aw b Q

end
end NewtonI.Coarse
