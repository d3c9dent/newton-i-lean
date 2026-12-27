import NewtonI.Spread.Saving

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread (cycle_rank rank_formula rank_map rising only_grow)
open VelocityTest hiding width trajectory gain gain_one gain_pos forward backward still start start' smooth atTime root_eq child
open CoulombR3.Section3.Lag (Circuit charge_pair box content box_mem box_m ball_eq box_eq sphere bounded_box slice_box update_mp patch Branches triangular)
open NewtonI.Lag
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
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


open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {I₀ J₀ : Full A.n} {S₀ : Finset (PairId A.n)} {e₀ f₀ : PairId A.n}

open NewtonI.Speed (exponent weight_cap)
theorem weight_grid (s : Stop.Usable P ch C₀ C)
    (low : ∃ e ∈ J₀.edgeSet, P.N^(x) ≤ P.eventW e) (rp : 0 < x) :
    ∃ i : Fin (Speed.bins bg), x ≤ exponent bg i ∧ Maximal P J₀ (exponent bg i) ∧
      ∃ e ∈ J₀.edgeSet, P.N^(exponent bg i-seedTau bg) ≤ P.eventW e := by
  have hp := seedTau_pos bg
  let g : ℕ → Prop := fun j => Maximal P J₀ (seedTau bg*j)
  have a : g ⌈2/seedTau bg⌉₊ := fun e m =>
    (weight_cap s e m).trans (Real.rpow_le_rpow_of_exponent_le P.one
      ((div_le_iff₀' hp).mp (Nat.le_ceil _)))
  have e : ∃ j, g j := ⟨_,a⟩
  let i : Fin (Speed.bins bg) := ⟨Nat.find e,Nat.lt_succ_of_le (Nat.find_min' e a)⟩
  have c : Maximal P J₀ (exponent bg i) := Nat.find_spec e
  have d : x ≤ exponent bg i := by
    obtain ⟨e,m,h⟩ := low
    exact le_of_not_gt fun v => (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one v).not_ge (h.trans (c e m))
  have z : 0 < Nat.find e := Nat.pos_of_ne_zero fun h => by
    simp only [Speed.exponent,i,h,Nat.cast_zero,mul_zero] at d
    linarith
  have b := Nat.find_min e (show Nat.find e - 1 < Nat.find e by omega)
  unfold g Speed.Maximal at b
  push Not at b
  obtain ⟨j,m,t⟩ := b
  refine ⟨i,by linarith,c,j,m,?_⟩
  have eq : exponent bg i-seedTau bg = seedTau bg*(↑(Nat.find e - 1) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ Nat.find e from z),Nat.cast_one,mul_sub,mul_one]
    rfl
  rw [eq]
  exact t.le

def Unmarked (P : Trial A) (bg : Background) (J : Full A.n) :=
  ∀ e ∈ J.edgeSet, e ∉ P.marked (nu bg)

lemma unmarked_clear (vc : Agrees P t₁) (u : Unmarked P bg (subgraph t₁)) : Speed.Clear t₁ := by
  intro j h
  have m : label t₁.q j.val ∈ (t₁.J.map H.hom).edgeSet := by
    rw [Subgraph.edgeSet_map]
    exact ⟨_,j.2,rfl⟩
  have v : label t₁.q j.val ∈ t₁.F := h.2.1
  rw [vc.2.2] at v
  exact u _ m v.2

def Qualifies (P : Trial A) (J : Full A.n) :=
  graphNullity J.coe ≤ 1 ∨ Two J P.eventW (P.N^mu₁)

def floorRate (b : ℝ) (J : Full A.n) :=
  if graphNullity J.coe ≤ 1 then b else mu₁

lemma choose_level (s : Stop.Usable P ch C₀ C) (o : Scene P bg I₀ J₀ S₀ k a₁ b₁)
    (u : Qualifies P J₀) :
    ∃ i : Fin (Speed.bins bg), seedEta bg ≤ exponent bg i ∧ floorRate b₁ J₀ ≤ exponent bg i ∧
      Maximal P J₀ (exponent bg i) ∧ ∃ e ∈ J₀.edgeSet, P.N^(exponent bg i-seedTau bg) ≤ P.eventW e := by
  have t : seedEta bg ≤ floorRate b₁ J₀ ∧ ∃ e ∈ J₀.edgeSet, P.N^(floorRate b₁ J₀) ≤ P.eventW e := by
    unfold floorRate
    split
    next a =>
      obtain ⟨e,m⟩ := o.cy.ne
      exact ⟨by unfold seedEta seedTau; linarith only [o.cy.params.range.2.2.1,seedB_pos bg],
        e,o.subset m,(o.one a).2 e m⟩
    next a =>
      obtain ⟨e,m,_,_,_,g,_⟩ := u.resolve_left a
      exact ⟨by unfold seedEta;linarith only [Speed.tau_nu bg,nu_small bg,lam_room bg,lam_pos bg],e,m,g⟩
  obtain ⟨i,j,u,v⟩ := weight_grid s t.2 ((seedEta_pos bg).trans_le t.1)
  exact ⟨i,t.1.trans j,j,u,v⟩


end
end NewtonI.Spread

