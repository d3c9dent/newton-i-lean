import NewtonI.Speed.Price
import CoulombR3.Section3.SpeedGrid

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Speed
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
   {t₀ : H.verts → ℝ}
   {o : Orientation q} {use : Set (Ed q)}
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}
open NewtonI.Seed

variable {I J : Full A.n} {t : Pass bg h₀ H} {d : Badge A t}
variable {v₁ : TreeVolume.Times t.q} {e₁ : Sym2 t.J.verts}
open Specification (Route delta extra inverseTree inflate)
variable {y : Sample A.n} {U : Set (Pins.Times A.n)}
variable {r : Bid A t.q} {tm : Timer t}
variable {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
open Specification (focus Core focus_meas slicePins combine project_combine PinsOut PinsIn extendIn)
variable {F : NewtonBackground} {J₀ : ℝ≥0∞}

open VelocityTest (keptSet Two upEdge downEdge imageEdge sub_product)
variable {e₀ f : PairId A.n} {M x ζ ρ h : ℝ}
open VelocityTest (code code_mem place)
variable {i₀ i₁ : Fin A.n} {r₀ s W : ℝ}
variable {P₁ : Trial A} {z' : TreeVolume.Config (Ed t.q)}
  {u v y₁ : t.J.verts}
open Specification (twig)
variable {b b' : t.J.verts → RoughPin} {z₀ : PhasePoint}
open Specification (replant_at)
variable {S : Set (Inside t)} {j : Core t.q t.J}
open NewtonI.Tree.PriceData
open VelocityTest (many)
variable {K : ℝ≥0∞}
open Specification (insideCost)
variable {test : Trial A → Prop} {b₀ : Stop.Known X (qChoice bg err h₀) σ}

lemma weight_cap (s : Stop.Usable P ch C₀ C) (e : PairId A.n) (m : e ∈ J.edgeSet) :
    P.eventW e ≤ P.N^(2:ℝ) := by
  induction e using Sym2.ind with
  | _ i j =>
    have ne : i ≠ j := (Subgraph.mem_edgeSet.mp m).ne
    have y := s.small _ (starEdge_connected ne) (starEdge_acyclic ne)
      (by rw [starEdge_ncard];exact (by decide : 1 ≤ 2).trans (k1_ge_two bg err))
    have d : (Set.toFinite (starEdge (A:=A) ne).edgeSet).toFinset = {s(i,j)} := by
      ext e; simp [starEdge_edge]
    rw [d,Finset.prod_singleton] at y
    exact y.trans (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [dTree_lt_tenth bg h₀]))

def bins (bg : Background) := ⌈2/seedTau bg⌉₊ + 1
def exponent (bg : Background) (j : Fin (bins bg)) := seedTau bg*j.val

theorem mesh (s : Stop.Usable P ch C₀ C)
    (low : ∃ e ∈ J.edgeSet, P.N^(1/3-ρ) ≤ P.eventW e) (rp : ρ ≤ 1/100) :
    ∃ i : Fin (bins bg), 1/3 ≤ exponent bg i + ρ ∧ Maximal P J (exponent bg i) ∧
      ∃ e ∈ J.edgeSet, P.N^(exponent bg i-seedTau bg) ≤ P.eventW e := by
  have hp := seedTau_pos bg
  let g : ℕ → Prop := fun j => Maximal P J (seedTau bg*j)
  have a : g ⌈2/seedTau bg⌉₊ := fun e m =>
    (weight_cap s e m).trans (Real.rpow_le_rpow_of_exponent_le P.one
      ((div_le_iff₀' hp).mp (Nat.le_ceil _)))
  have e : ∃ j, g j := ⟨_,a⟩
  let i : Fin (bins bg) := ⟨Nat.find e,Nat.lt_succ_of_le (Nat.find_min' e a)⟩
  have c : Maximal P J (exponent bg i) := Nat.find_spec e
  have d : 1/3 - ρ ≤ exponent bg i := by
    obtain ⟨e,m,h⟩ := low
    exact le_of_not_gt fun v => (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one v).not_ge (h.trans (c e m))
  have z : 0 < Nat.find e := Nat.pos_of_ne_zero fun h => by
    simp only [exponent,i,h,Nat.cast_zero,mul_zero] at d
    linarith
  have b := Nat.find_min e (show Nat.find e - 1 < Nat.find e by omega)
  unfold g Maximal at b
  push Not at b
  obtain ⟨j,m,t⟩ := b
  refine ⟨i,by linarith,c,j,m,?_⟩
  have eq : exponent bg i-seedTau bg = seedTau bg*(↑(Nat.find e - 1) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ Nat.find e from z),Nat.cast_one,mul_sub,mul_one]
    rfl
  rw [eq]
  exact t.le


end
end NewtonI.Speed
