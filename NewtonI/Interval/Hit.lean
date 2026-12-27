import NewtonI.Near.Paper
import NewtonI.Speed.Tests

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.Interval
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

open NewtonI.Speed (Sheet Clear)
open NewtonI.Chord (Stock)
variable {Q : Trial A} {k : ℕ} {E : Set (Tree.Sample A.n)}
 {h : Mount t₁} {j : Core t₁.q t₁.J} {ℓ : ℝ}

open NewtonI.Physical.PinLedger
variable {p : LocalTestParams} {s₁ s₂ : ℝ} {i : ℕ}

def Listed (bg : Physical.Background) (p : LocalTestParams) :=
  p = testParams bg ∨ ∃ i ≤ Gcut bg, p = pinParam bg i

lemma Listed.range (lp : Listed bg p) : seedB bg ≤ p.nu ∧ p.nu ≤ nu bg ∧ p.lamStar = lamStar bg := by
  rcases lp with rfl|⟨i,hi,rfl⟩
  · exact ⟨pin_level_le bg _,le_rfl,rfl⟩
  exact ⟨(pinLevels_strictAnti bg (show i < Gcut bg + 2 by omega)).le,pin_level_le bg i,rfl⟩

lemma L_spec (s : PrefixOK P ch C₀) : P.L = testParams bg := by rw [Trial.L,s.choice];rfl

lemma Listed.regular (lp : Listed bg p) (s : Stop.Usable P ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n) (mt : Matches bg A A.n) :
    P.G.Tests p ∧ P.G.Sizes p P.K ∧ ∀ e, P.G.isolated p e ↔ P.G.isolated P.L e := by
  rcases lp with rfl|⟨i,hi,rfl⟩
  · rw [←L_spec s.toPrefixOK]
    exact ⟨s.stop.tests,P.sizes s.stop,fun _ => Iff.rfl⟩
  have b := s.toPrefixOK.facts tune mt i hi
  exact ⟨s.pin i hi,b.sizes,b.iso⟩

structure Hit (P : Trial A) (bg : Physical.Background) (p : LocalTestParams)
    (e : Physical.Edge A.n) (s₁ s₂ : ℝ) : Prop where
  listed : Listed bg p
  actual : Stop.IntervalHit P p e
  iso : P.G.isolated P.L e
  wt : P.N^(1-4*p.chi)*P.G.Q e^2 ≤ P.G.w e
  big : P.N^(3/10:ℝ) < P.G.w e
  thin : P.G.h e ≤ P.N^(-3*p.nu + 3*p.chi)
  window : ∀ t ∈ Icc s₁ s₂, |t-P.G.τ e| ≤ 2*P.G.H p
  sum : P.N^(-10*p.chi) ≤ P.G.totalD e (Icc s₁ s₂)
  low : ∀ f, e.Adj f → P.G.w f ≤ P.N^lamStar bg

lemma arise (lp : Listed bg p) (s : Stop.Usable P ch C₀ C)
    (tune : Tuned bg ch Mp C₀ A.n) (mt : Matches bg A A.n) (he : Stop.IntervalHit P p e) :
    ∃ s₁ s₂, Hit P bg p e s₁ s₂ := by
  have hp := he
  obtain ⟨a,b,_,_,_,l,q,w,sum⟩ := hp
  obtain ⟨te,sz,iso⟩ := lp.regular s tune mt
  obtain ⟨u,v,x,hx,bx⟩ := P.G.occurrence p sz te q w
  have := (P.G.extra e).ω.finite
  have hw : P.N^(1-4*p.chi)*P.G.Q e^2 ≤ P.G.w e := w.trans (measureReal_mono (subset_univ _))
  refine ⟨a,b,lp,he,(iso _).mp u,hw,?_,v,?_,sum,?_⟩
  · refine lt_of_lt_of_le ?_ hw
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Real.rpow_nonneg P.nn.le _) q 2) (Real.rpow_nonneg P.nn.le _))
    rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
    apply Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
    push_cast; unfold LocalTestParams.chi; linarith only [p.hnu_pos]
  · intro t ht
    have pn : 0 ≤ P.G.H p := Real.rpow_nonneg P.nn.le _
    exact abs_le.mpr (by constructor <;>
      linarith only [ht.1,ht.2,hx.1,hx.2,(abs_le.mp bx).1,(abs_le.mp bx).2,l,pn])
  intro f af
  rw [←lp.range.2.2]
  apply te.deflection e f (P.adj.mpr af)
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one ?_) (pow_pos (P.G.QQ e) 2)) hw
  unfold LocalTestParams.chi LocalTestParams.rhoStar
  linarith only [p.hnu_lt,p.hlamStar_lo,p.hlam_pos]

lemma Hit.adjacent (h : Hit P bg p e s₁ s₂) (af : e.Adj f) (s : PrefixOK P ch C₀) :
    Adjacent P bg e f := by
  rcases h.listed with rfl|⟨i,hi,rfl⟩
  · exact ⟨af,.inl (Speed.local_split.mpr (.inr (.inr (.inr (L_spec s ▸ h.actual)))))⟩
  exact ⟨af,.inr ⟨i,hi,h.actual⟩⟩

end
end NewtonI.Interval
