import NewtonI.Tree.Tiny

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

def tinyCoeff (A : Cover.Family) (a : ℝ) :=
  tinyScale A * (A.T+a) * unitBallVolumeR3^2 * (stretch A*A.b)^6

lemma tiny_identity {N X Y V K S : ℝ} (n : 0 < N) (c : S^3 = N⁻¹) :
    N * K * (Y * ((V*(X*S)^3) * (V*(X*S)^3))) =
      N⁻¹ * (K * Y * V^2 * X^6) := by
  rw [mul_pow,c]
  field_simp

lemma tiny_positive (P : Trial A) : 0 < tinyScale A ∧ 0 < tinyWidth A := by
  have e := A.bp
  have q := A.D.hs
  have v := P.pos_C
  rw [tiny_scale P,tinyWidth,stretch_eq P,Trial.K,Local.Edges.common,Cover.Family.S]
  constructor <;> positivity

theorem tiny_mass (P : Trial A) (ha : 0 < a) :
    volume.withDensity (tinyPrice A a).bill univ ≤
      ENNReal.ofReal (P.N⁻¹ * tinyCoeff A a) := by
  have hb : InBox (tinyPrice A a).bill a A.T (tinyWidth A) (tinyWidth A) (tinyHeight A) := by
    intro j hj
    by_cases g : j ∈ slab a A.T (tinyWidth A) (tinyWidth A)
    · exact ⟨g,by simp [tinyPrice,g]⟩
    simp [tinyPrice,g] at hj
  obtain ⟨s,t⟩ := tiny_positive P
  have h : 0 < tinyHeight A := mul_pos P.nn s
  apply (hb.mass t.le t.le A.D.B.hT ha h.le).trans_eq
  rw [tinyHeight,tinyWidth,tinyCoeff,show stretch A*(A.S*A.b)=stretch A*A.b*A.S by ring]
  have cube : A.S^3 = P.N⁻¹ := by rw [show A.S = Pair.scale A.n from A.scale];exact Pair.scale_cube _
  exact congrArg ENNReal.ofReal (tiny_identity P.nn cube)

end
end NewtonI.Tree
