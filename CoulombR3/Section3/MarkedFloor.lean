import CoulombR3.Section3.MarkedPermit
import CoulombR3.Section3.MarkedRate
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}

variable {pair : a.J.verts × a.J.verts} (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (s₀ : Sample n (minR r B) (sizeR r B) B.T B.Tbar A) (bd : TreeVolume.Bounded r B A n)
    {τ u₁ J₂ F Y₁ : ℝ} {cost : ℝ≥0∞}


open Residence
namespace Paper

variable {μ τ₀ : ℝ} {X Y₁' : ℝ → PhasePoint} {I₀ D₁ : Full n} {S₀ : Finset (Sym2 (Fin n))}
    {a₁ a₂ : ℝ} {e : LocalEdge P}
    (occ : Occurrence r B A b₀ η a₁ a₂ k hn hc I₀ D₁ S₀)

include occ in
lemma chord_weight (et : 0 < η) (e : Sym2 (Fin n)) (m : e ∈ D₁.edgeSet) :
    (n:ℝ)^(-(4*r.α)) ≤ Section3.total B A (labels hn hc) e := by
  have pn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  by_cases h : e ∈ I₀.edgeSet
  · have u : negContrib n (Section3.total B A (labels hn hc)) e ≤
        Reduction.loss n (Section3.total B A (labels hn hc)) I₀ :=
      Finset.single_le_sum (fun j _ => negContrib_nonneg n _ j)
        ((Set.Finite.mem_toFinset _).mpr h)
    exact (Real.rpow_le_rpow_of_exponent_le pn.le
      (neg_le_neg ((u.trans occ.cost).trans (by linarith [r.ha])))).trans
        ((rpow_neg_negContrib_le pn _ (occ.seed.2.1 e h)).trans (min_le_right ..))
  exact (WindowTest.fresh pn.le et r.ha occ.seed.1 occ.grown.done.1 e m h).1

def exponent (r : Coordinates.Range) (μ : ℝ) := -1+12*μ+4*r.α

lemma weighted {H M : ℝ} (h : (n:ℝ)^(-(4*r.α)) ≤ M) (hp : 0 ≤ H) (pn : 0 < (n:ℝ)) :
    ENNReal.ofReal (M⁻¹*(n:ℝ)⁻¹)*ENNReal.ofReal ((n:ℝ)^(12*μ)*H) ≤
      power n (exponent r μ)*ENNReal.ofReal H := by
  have m := (Real.rpow_pos_of_pos pn _).trans_le h
  have u := inv_anti₀ (by positivity) h
  rw [Real.rpow_neg pn.le,inv_inv] at u
  rw [FirstEquality.power,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)⁻¹))
    (by positivity : 0 ≤ (n:ℝ)^(12*μ)*H)).trans_eq ?_
  rw [exponent,Real.rpow_add pn,Real.rpow_add pn,Real.rpow_neg_one]
  ring

include s₀ in
lemma plain_high : 1 ≤ opening r B (sizeR r B) := by
  linarith [open_four r B s₀.rad]

end Paper

end
end CoulombR3.Section3.TwoChords
