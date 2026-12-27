import NewtonI.Tree.Reach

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
variable {e f : Edge A.n} {t : ℝ}
open Weights


structure PriceData where
  N : ℝ
  T : ℝ
  A₀ : ℝ
  a : ℝ
  R : ℝ
  b : ℝ
  δ : ℝ
  c : ℝ
  D : ℝ

namespace PriceData
variable (F : PriceData)
abbrev Z := F.A₀ * Real.log F.N
abbrev len := blockLen F.T F.N
abbrev floorR := lowerR F.N F.δ
def lift (w : ℝ) :=
  1 + if w ≤ F.N^(-F.c/2) then F.N^F.D else 0

def kernelV (u : R3) := F.lift ‖u‖ / (1+‖u‖)^8

def window (z : PhasePoint) :=
  F.floorR ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ F.R ∧ ‖z.2‖ ≤ F.b^2

def inNeg (j : RoughPin) :=
  F.window (pre j).2 ∧ j.1 ∈ Icc (-band F.N F.a (pre j).2) 0

def inPos (j : RoughPin) := F.window j.2 ∧ j.1 ∈ Ioc 0 F.T

def debit (D : ℝ → ℝ) (j : RoughPin) :=
  F.len⁻¹ * (‖j.2.1‖^2)⁻¹ + (1+D j.1) * FreePin.W F.N ‖j.2.1‖ ‖j.2.2‖

def minus (j : RoughPin) := (Set.ofPred F.inNeg).indicator
  (fun r => ENNReal.ofReal (F.kernelV r.2.2 * start F.N F.a (pre r).2)) j
def plus (D : ℝ → ℝ) (j : RoughPin) := (Set.ofPred F.inPos).indicator
  (fun r => ENNReal.ofReal (F.kernelV r.2.2 * F.debit D r)) j

def ordinary (D : ℝ → ℝ) (j : RoughPin) :=
  ENNReal.ofReal F.Z⁻¹ * (F.minus j + F.plus D j)

structure Sound : Prop where
  n : 3 ≤ F.N
  short : 0 < F.T
  a0 : 0 < F.A₀
  back : 0 < F.a
  radius : 1 ≤ F.R
  df : 0 ≤ F.δ
  shallow : F.δ ≤ 1
  rate : 4*F.D ≤ F.c
  cost : F.N^F.D ≤ F.b
  large : 1 ≤ F.b

lemma kernel_meas : Measurable F.kernelV := by
  have x : Measurable fun u : R3 => F.lift ‖u‖ :=
    measurable_const.add (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const)
  exact x.div (by fun_prop)

lemma window_meas : MeasurableSet (Set.ofPred F.window) := by
  exact (measurableSet_le measurable_const (measurable_fst.norm)).inter
    ((measurableSet_le measurable_fst.norm measurable_const).inter
      (measurableSet_le measurable_snd.norm measurable_const))

lemma neg_meas : MeasurableSet (Set.ofPred F.inNeg) := by
  have m := pre_cont.measurable.snd
  have h : MeasurableSet {j : RoughPin | j.1 ∈ Icc (-band F.N F.a (pre j).2) 0} :=
    (measurableSet_le ((band_meas F.N F.a).comp m).neg measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  exact (m F.window_meas).inter h

lemma pos_meas : MeasurableSet (Set.ofPred F.inPos) :=
  (measurable_snd F.window_meas).inter (measurable_fst measurableSet_Ioc)

lemma minus_meas : Measurable F.minus :=
  ((F.kernel_meas.comp measurable_snd.snd).mul
    ((start_meas F.N F.a).comp pre_cont.measurable.snd)).ennreal_ofReal.indicator F.neg_meas

lemma debit_meas {D : ℝ → ℝ} (m : Measurable D) : Measurable (F.debit D) := by
  unfold debit FreePin.W FreePin.q; fun_prop

lemma plus_meas {D : ℝ → ℝ} (m : Measurable D) : Measurable (F.plus D) :=
  ((F.kernel_meas.comp measurable_snd.snd).mul (F.debit_meas m)).ennreal_ofReal.indicator F.pos_meas

lemma ordinary_meas {D : ℝ → ℝ} (m : Measurable D) : Measurable (F.ordinary D) :=
  measurable_const.mul (F.minus_meas.add (F.plus_meas m))

lemma ordinary_fin (D : ℝ → ℝ) (j : RoughPin) : F.ordinary D j ≠ ⊤ := by
  unfold ordinary minus plus indicator
  split_ifs <;> finiteness
end PriceData

def priceData (A : Cover.Family) (bg : Background) {err : ℝ} {h : 0 < err}
    (ch : FixedChoice bg err h) (a : ℝ) : PriceData where
  N := A.n
  T := A.T
  A₀ := ch.A₀
  a := a
  R := 2 * rangeX bg h
  b := A.b
  δ := (qChoice bg err h).df
  c := (qChoice bg err h).c
  D := (qChoice bg err h).D

lemma Trial_price_sound (b : PrefixOK P ch C₀) (m : Matches bg A A.n) :
    (priceData A bg ch P.P.a.a).Sound := by
  have hh : P.q.df ≤ 1 := by
    have ht := P.L.hlam_lt
    norm_num at ht
    have k : P.q.κ ≤ P.L.nu :=
      le_of_not_gt fun h => (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one h).not_ge
        (P.scale.symm.le.trans P.b_nu)
    linarith [P.L.hnu_lt,P.q.shallow]
  have hD : P.N^P.q.D ≤ A.b :=
    (Real.rpow_le_rpow_of_exponent_le P.one P.q.deep).trans_eq P.scale.symm
  have hR : 1 ≤ 2*rangeX bg h₀ := by
    rw [rangeX,←cvel_eq b m,←m.2.2.2.1]
    linarith [A.mass,P.big_vel]
  have hg : 4*P.q.D ≤ P.q.c := by linarith [P.q.deep,P.q.hc]
  have hx := P.q.hf
  rw [b.choice] at hh hD hg hx
  exact ⟨P.P.sample,A.D.B.hT,ch.hA,P.P.a.back,hR,hx.le,hh,hg,hD,A.b1⟩

end
end NewtonI.Tree

