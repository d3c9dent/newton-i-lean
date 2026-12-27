import NewtonI.Tree.SlowLaw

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

structure Price where
  raw : RoughPin → ℝ≥0∞
  bill : RoughPin → ℝ≥0∞
  source : Measurable raw
  target : Measurable bill
  fin : ∀ j, bill j ≠ ⊤

def stencil (Q : Trial A) (F : PriceData) (q : Branch H) (i : Ed q) :=
  F.ordinary (bonus Q (physicalEdge Q q i))

def ordinaryPrice (Q : Trial A) (F : PriceData) (q : Branch H) (d : ℝ) (i : Ed q) : Price where
  raw := stencil Q F q i
  bill := if lost q i then bridgeRate F d else stencil Q F q i
  source := F.ordinary_meas (bonus_meas Q _)
  target := by split
               · exact bridge_meas ..
               exact F.ordinary_meas (bonus_meas Q _)
  fin j := by split
              · exact bridge_fin _ _ _ _ _ j
              exact F.ordinary_fin _ j

def distinguishedPrice (A : Cover.Family) (bg : Background) (a : ℝ) : Price where
  raw := fun _ => ENNReal.ofReal (slowHeight A.n (nu bg))
  bill := slowPin a A.T A.n (nu bg) (stretch A)
  source := measurable_const
  target := slow_meas ..
  fin := slow_fin _ _ _ _ _

def planPrice (Q : Trial A) (bg : Background) (F : PriceData) (q : Branch H) (d : ℝ)
    (tag : Set (Ed q)) (i : Ed q) :=
  if i ∈ tag then distinguishedPrice A bg F.a else ordinaryPrice Q F q d i

def takeFee (q : Branch H) (π : Ed q → Price) (i : Ed q) (j : RoughPin) :=
  ENNReal.ofReal (A.n:ℝ)⁻¹ * (π i).raw j

def Settles (o : Orientation q) (use : Set (Ed q)) (v : Times q) (L : Layout H.verts)
    (s : ℝ) (P : Trial A) (K : ℝ≥0∞) (i : Ed q) (ν : Price) (u : Signal) :=
  u.rate (v i) ≤ toll (v i,actual o v P i) *
    (ENNReal.ofReal (A.n:ℝ)⁻¹ * ν.raw (v i,actual o v P i)) ∧
  ∀ z, MatchesPins o x use v L s P z →
    ENNReal.ofReal (A.n:ℝ)⁻¹ * ν.raw (v i,actual o v P i) ≤ charge q K i * ν.bill (v i,z.1 i)

lemma paired_fuse (c : Frame p q) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (o : Orientation q) (h : i.val ∈ q.order.R.edgeSet) :
    P.G.fuse P.L (physicalEdge P q i) := by
  rw [c.pair,o.names] at h
  rw [physicalEdge,oriented_key o]
  exact (Restore.pair_low a (o.child i) (o.father i) h).listed

lemma distinguished_kept (c : Scheme bg h₀ p q x d) (a : Ready P ch Mp C₀ p l (pad q v) t₀)
    (o : Orientation q) (h : P.G.fuse P.L (physicalEdge P q i)) : ¬ lost q i := by
  intro g
  have low := ((P.proposition_local a.stop).fusion _ h).2.1
  have exp : d < 1/3-5*P.L.nu := by
    rw [nu_eq a.toPrefixOK]
    linarith only [(span_small c.band).2,nu_short bg]
  exact (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one exp).not_ge
    (low.trans (lost_price c a.script o g))

lemma toll_ge (j : RoughPin) : 1 ≤ toll j := by
  rw [toll,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

end
end NewtonI.Tree
