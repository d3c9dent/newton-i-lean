import NewtonI.Chord.Separation

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Chord
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Anchor NewtonI.Lag NewtonI.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {n : ℕ} {N M ζ : ℝ} {w : V}
open CoulombR3.Section2.Particles CoulombR3.Section3.Coordinates PinMoment CoulombR3.Section3.Coordinates.Range Reduction.Blocks
open CoulombR3.Section3.Coordinates.Replay Repeat Reduction TreeVolume Restoration

open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
variable {A : Cover.Family} {P : Trial A} {H : Full A.n} {B : Coarse.Kit}
  {bg : Physical.Background} {err C₀ C a₀ d Z D₀ ε η θ : ℝ} {h₀ : 0 < err}
  {ch : FixedChoice bg err h₀} {Mp : ℕ} {K : ℝ≥0∞}
  {r : CoulombR3.Section3.Coordinates.Range}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}

attribute [local instance high] smulPair smulPhase
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
  {ρ ρ₀ bM H₁ D₁ δ₁ τ Δ O : ℝ} {x : V} {fixed mode : Bool}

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
open CoulombR3.Section3.Anchor (Input PinsLeft Others rest merge merge_same merge_other merge_m
  area_pos area_scale rangeBox)
open NewtonI.Predict (depth)

open Pivot NewtonI.Anchor.Mount
namespace Actual
variable {h : Mount t₁} {y : Input h.slot} [Short B]
  (pic : Picture P ch Mp C₀ C a₀ t₁ m₀ r₁ tm z₀) (att : h.Attached e)
  (o : Only P (subgraph t₁) e) (g : Ready bg P)
  (mild : Mild P e fixed) (pr : A.H = bg.H) (fld : Coarse.Field A B L) (back : a₀ = B.Tbar)
  (nest : Nested t₁) (loc : Local tm)
  (cert : h.Witness B fixed L P mode (focus t₁.J z₀).1 y)

  (mtch : Physical.Matches bg A A.n) (tr : P.traceSize) (li : P.light)
  {C₁ k₀ : ℝ} (f₁ : Rates k₀ W C₁ H₁ P.N) (cl : Clear h.toFrame (gap P.N) (floorV P.N) y)
  {a₂ : t₁.J.verts × t₁.J.verts}

include pic att o g fld back cert mtch tr li f₁ cl in
lemma actual (band : ¬h.slow → Booked P bg e (z₀.1 h.slot.val).1) :
    Simulation h.toFrame B (reach A L fixed) (breadth bg A.b) (breadth bg A.b)
      (P.G.Q e) P.P.s P.N (h.bundle y) (h.compare B fixed L mode y) := by
  have fits : P.P.s ≤ B.T := P.P.duration.trans_eq fld.time.symm
  have low := (P.G.path e).scale_lower 0 (P.G.path e).zero
  have iso := o.iso g.stop
  refine ⟨fits,by rw [←neg_div];exact low,?_,?_,?_,?_⟩
  · intro i m
    rw [cert.times h]
    exact Icc_subset_Icc le_rfl fits (Mount.clock pic fld back _)
  · exact fun i t ht => (norm_snd_le _).trans (cert.bounded h i t ht)
  · intro i j a b ne t ht
    have m := (both att g cert mtch tr li f₁ iso ht).1
    rcases endpoints h i j a b ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact m
    rw [norm_sub_rev];exact m
  intro i hl ht x y₀ m k ne
  have gap₁ := (cl.2 _ hl).2.2
  rw [cert.atSlot] at gap₁
  have w : 1 ≤ breadth bg A.b := one_le_pow₀ g.wallet_one
  have q : P.G.Q e * Pivot.gap P.N ≤ breadth bg A.b * (P.G.path e).r (h.bundle y i).1 := by
    by_cases u : h.slow
    · exact (slow_sep g ht iso ((Mount.slow_iff pic att).mp u)).trans
        (le_mul_of_one_le_left ((P.G.path e).rad _ ht).le w)
    exact quick_sep g mtch ht iso (band u) gap₁
  have j := q.trans (mul_le_mul_of_nonneg_left (both att g cert mtch tr li f₁ iso ht).2
    (zero_le_one.trans w))
  rcases endpoints h x y₀ m k ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact j
  rw [norm_sub_rev];exact j
end Actual

end
end NewtonI.Chord

