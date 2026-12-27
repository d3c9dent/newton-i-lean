import NewtonI.Anchor.Estimate

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Anchor
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ : ℝ} {w : Sym2 V → ℝ}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P Q : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : Pair} {fixed mode : Bool}

open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

variable {e f : Physical.Edge A.n}
open scoped Sym2
open NewtonI.Coarse (phaseAt)
open TreeVolume.Kick (cast_sub)
variable {h : Mount t₁}
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (sc : Stable bg P)
open NewtonI.Predict (depth)

def Booked (P : Trial A) (bg : Physical.Background) (e : Physical.Edge A.n) (t : ℝ) :=
  |t - P.G.τ e| ≤ Predict.slack bg A * P.G.h e

lemma booked_of (stop : P.Stopped) {pr : P.Prescribed Mp}
    (big : P.N^mu₀ ≤ P.G.w e) (key₁ : key e ∈ pr.edges)
    (mem : key e ∈ H.edgeSet) (g : t₀ ∈ timesOf P bg C (decode t₁) pr) :
    Booked P bg e (t₀ (key e)) := by
  have a := (g.1 (key e) mem).1
  have h : P.strongCentreReq pr (key e) := by
    unfold strongCentreReq
    rw [Trial.label,edge_key]
    have l := P.L.hlam_lt
    norm_num at l
    refine ⟨(P.proposition_local stop).large _ ?_,?_,Or.inl key₁⟩
    · exact (Real.rpow_le_rpow_of_exponent_le P.one
        (by norm_num [mu₀]; linarith only [l])).trans big
    exact (Real.rpow_le_rpow_of_exponent_le P.one (by norm_num [mu₀])).trans big
  simp only [goodQ,ite_eq_left h,Trial.label,edge_key] at a
  exact le_of_not_gt a.2

namespace Mount

include pic att o in
theorem l_anchoraccurate [Short B] (w : Mild P e fixed) (g : Ready bg P)
    (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
    (band : ¬h.slow → Booked P bg e (z₀.1 h.slot.val).1) :
    let p := (focus t₁.J z₀).1
    let t := pin (p h.slot).1
    (¬h.slow → ∀ y : PhasePoint, ‖y-P.P.z t e.l‖ ≤ primary P.N →
      h.Accurate B L fixed false P (followAt A (depth P) fixed t (h.fast (p h.slot) y)) p) ∧
    (h.slow → ∀ x, ‖x-recorded P e 0‖ ≤ primary P.N →
      h.Accurate B L fixed true P (followAt A (depth P) fixed 0 x) p) := by
  intro p t
  constructor
  · intro m y ini
    have time : t ∈ P.P.J := ⟨le_max_right ..,max_le (clock pic fld back h.slot.val).2 P.P.origin⟩
    have z : h.fast (p h.slot) y = (y,y+(P.P.z t e.r-P.P.z t e.l)) := normal pic att o m y
    rw [z]
    refine accurate pic att o w g pr fld back ?_ time ?_
    · refine ⟨mt (slow_iff pic att).mpr m,pos_part_center_le (P.G.nearest e).1 (band m),?_⟩
      simp only [sep,recorded,Prod.fst_add,Prod.fst_sub];abel
    refine max_le ini ?_
    change ‖y+(P.P.z t e.r-P.P.z t e.l)-P.P.z t e.r‖ ≤ _
    rw [show y+(P.P.z t e.r-P.P.z t e.l)-P.P.z t e.r = y-P.P.z t e.l by abel]
    exact ini
  intro l x ini
  exact accurate pic att o w g pr fld back
    (show (0:ℝ) = 0 ∧ _ from ⟨rfl,(slow_iff pic att).mp l⟩) P.P.zero ini

end Mount

end
end NewtonI.Anchor

