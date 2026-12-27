import NewtonI.Seed.Rent

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Seed
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 190000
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
variable {e : Edge A.n} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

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

def ceiling (bg : Background) := 2 * (seedLimit bg:ℝ)

lemma core_le (P : Trial A) (s : (subgraph t).edgeSet.ncard ≤ seedLimit bg) :
    coreInv P t ≤ P.N ^ ceiling bg := by
  let D := FirstEquality.retained H t.q.tree ∩ Reduction.edges (subgraph t)
  have h : D.card ≤ seedLimit bg :=
    (Finset.card_le_card Finset.inter_subset_right).trans ((card_edges _).le.trans s)
  change (∏ e ∈ D, (P.eventW e)⁻¹) ≤ _
  have one (e : PairId A.n) : (P.eventW e)⁻¹ ≤ P.N^(2:ℝ) := by
    have u := P.minimum_weight (P.label e)
    rw [Real.rpow_neg P.nn.le] at u
    have z := one_div_le_one_div_of_le (inv_pos.mpr (Real.rpow_pos_of_pos P.nn _)) u
    rw [one_div,one_div,inv_inv] at z
    exact z.trans (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num))
  refine (Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (P.event_pos i)).le)
    (fun i _ => one i)).trans ?_
  rw [Finset.prod_const,← Real.rpow_mul_natCast P.nn.le]
  exact Real.rpow_le_rpow_of_exponent_le P.one
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num))

variable (b₀ : Stop.Known X (qChoice bg err h₀) σ)
def protect (t : Pass bg h₀ H) (r : Bid A t.q) : Bid A t.q where
  gate := {p | Guard (X p.1) t} ∩ r.gate
  value p := min (r.value p) (power A.n (ceiling bg))
  gateB := ((guardB b₀ t).comp measurable_fst).both r.gateB
  valueB := r.valueB.min measurable_const

include b₀ in
lemma protected_cover {b : ℝ≥0∞} (g : Guard (X y) t) (l : Covers (X y) t r y U b) :
    Covers (X y) t (protect b₀ t r) y U b := by
  intro v h
  obtain ⟨i,j⟩ := l v h
  refine ⟨⟨g,i⟩,le_min j ((part_le ..).trans ?_)⟩
  exact (mul_le_of_le_one_right' (min_le_right ..)).trans
    (ENNReal.ofReal_le_ofReal (core_le (X y) g.2.2.2))

def clip (t : Pass bg h₀ H) (L : Inside t → ℝ≥0∞) :=
  fun z => min (L z) (power A.n (ceiling bg))

include b₀ in
lemma major_clip {L : Inside t → ℝ≥0∞}
    (f : Major ch Mp C₀ C a t d r tm L) :
    Major ch Mp C₀ C a t d (protect b₀ t r) tm (clip t L) := by
  intro P z p
  exact min_le_min (f P z ⟨p.guard,p.us,p.reg,p.gate.2,p.seen,p.fan⟩) le_rfl

lemma clip_pay (Q : Trial A) (ch : FixedChoice bg err h₀) (a : ℝ) (t : Pass bg h₀ H)
    (L : Inside t → ℝ≥0∞) (direct : Set (Ed t.q) := ∅) :
    localCost Q ch a t (clip t L) direct ≤ localCost Q ch a t L direct :=
  lintegral_mono fun _ => min_le_left ..

end
end NewtonI.Seed


