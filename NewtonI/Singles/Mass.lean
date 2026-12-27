import NewtonI.Singles.Chord
import NewtonI.Plain.Model

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
open Coarse
open FirstEquality (power)
variable {Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))}
variable (b : Plate ch Mp C₀ C a δ t d h u Q Z)
include b
lemma Plate.rate (i : Ed t.q) :
    Tree.laws (Plain.fees Q ch a δ t) i univ ≤ ENNReal.ofReal (fixedMass ch a) *
      (if i ∈ tags t then power A.n (-(1/2:ℝ)) else 1) := by
  apply (b.control i).mass.trans
  have b := b.matched
  have eq : (priceData A bg ch a).T = bg.T := b.2.1
  unfold massLimit
  split_ifs with l
  · refine le_trans (b:=power A.n (-(1/2:ℝ))) ?_ (le_mul_of_one_le_left' ?_)
    · exact power_le Q.one (by linarith [nu_short bg])
    · exact ENNReal.one_le_ofReal.mpr (le_max_left ..)
  · rw [mul_one,eq]
    exact ENNReal.ofReal_le_ofReal ((le_max_right ..).trans (le_max_right ..))
  · rw [mul_one,eq,Physical.Prefix.profileConst,b.2.1,b.2.2.1]
    exact ENNReal.ofReal_le_ofReal ((le_max_left ..).trans (le_max_right ..))

lemma Plate.no_tax (i : Ed t.q) :
    Tree.laws (Plain.fees Q ch a δ t) i univ ≤ ENNReal.ofReal (fixedMass ch a) := by
  refine (b.rate i).trans (mul_le_of_le_one_right' ?_)
  split
  · exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos Q.one (by norm_num))
  exact le_rfl

lemma Plate.finite (i : Ed t.q) : IsFiniteMeasure (Tree.laws (feesAt Q ch a δ t h u) i) := by
  constructor
  by_cases ne : i = h
  · subst i
    exact lt_of_le_of_lt b.price ENNReal.ofReal_lt_top
  rw [b.same _ ne]
  exact lt_of_le_of_lt (b.no_tax i) ENNReal.ofReal_lt_top

lemma Plate.zero_depth {j : Fin (Weights.bins A.n)} (e : u = some j)
    (ne : (⋃ r, Z r).Nonempty) : h ∉ tags t := by
  subst u
  obtain ⟨z,hz⟩ := ne
  obtain ⟨r,hz⟩ := mem_iUnion.mp hz
  obtain ⟨P,p⟩ := b.scene _ _ hz
  have v : DepthBand P (physicalEdge P t.q h) (dyad j) (df bg err) := p.flag.1.check
  have ok := tag_valid p.flag.1.script p.us.toPrefixOK p.flag.1.dist
  exact fun m => v.outside p.us.toPrefixOK (ok.2 h m)

lemma Plate.rectangle :
    lawAt Q ch a δ t h u (⋃ r, Z r) ≤
      (ENNReal.ofReal ((mode u).cost A bg a (df bg err)) *
        (∏ i ∈ Finset.univ.erase h, Tree.laws (Plain.fees Q ch a δ t) i univ)) *
      (boxFee bg h₀ C₀ * power A.n (3*dg bg err/2)) := by
  haveI := b.finite
  have sub : (⋃ r, Z r) ⊆ univ ×ˢ box bg h₀ C₀ A.n := by
    intro z hz
    obtain ⟨r,hz⟩ := mem_iUnion.mp hz
    obtain ⟨P,w⟩ := b.scene _ _ hz
    exact ⟨mem_univ _,w.root b.cal b.matched⟩
  refine (measure_mono sub).trans ?_
  rw [lawAt,Measure.prod_prod,box_volume,Measure.pi_univ,
    ←Finset.mul_prod_erase _ _ (Finset.mem_univ h)]
  refine mul_le_mul' (mul_le_mul' b.price ?_) le_rfl
  exact le_of_eq (Finset.prod_congr rfl fun i hi =>
    congrArg (fun μ : Measure RoughPin => μ univ) (b.same _ (Finset.mem_erase.mp hi).1))

end
end NewtonI.Singles

