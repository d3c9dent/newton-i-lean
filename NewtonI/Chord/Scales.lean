import NewtonI.Chord.Cover
import NewtonI.Anchor.Pins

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

open NewtonI.Tree (physicalEdge)
namespace Pivot
variable {k₀ : ℝ} (rates : Rates k₀ W C H₁ P.N)

lemma low_q (p : floorV N ≤ 1) {x y u : ℝ} (px : 0 ≤ x) (pu : 0 ≤ u)
    (v : floorV N/4 ≤ y) : floorV N/4 ≤ min 1 (x+y+u) :=
  le_min (by linarith) (by linarith)

lemma point_weight (w : P.N^(-alpha0) ≤ P.G.w e) (ht : t ∈ edgeSupport P e)
    (h : t ∉ P.pointBad e (d2 bg)) :
    (P.G.path e).r (max t 0) * (P.G.path e).q (max t 0) ≤ P.N^(-1/2+1/100+alpha0/2) := by
  have d : (P.G.path e).clip t = max t 0 :=
    min_eq_right (max_le ht.2 P.P.origin)
  unfold pointBad Weights.Pulse.out at h
  simp only [Set.mem_ofPred_eq,not_lt,d] at h
  have a := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos P.nn _) w
    (by norm_num : (-(1:ℝ)/2) ≤ 0)
  refine h.trans ((mul_le_mul_of_nonneg_left a (Real.rpow_nonneg P.nn.le _)).trans ?_)
  rw [←Real.rpow_mul P.nn.le,←Real.rpow_add P.nn]
  apply Real.rpow_le_rpow_of_exponent_le P.one
  linarith only [d2_lt bg]

include rates in
lemma wire {q : Branch H} (o : TreeVolume.Orientation q) (v : TreeVolume.Times q) (j : Ed q)
    (speed : floorV P.N < ‖z.2‖) (gap₁ : gap P.N < |v j|)
    (ht : v j ∈ edgeSupport P (physicalEdge P q j))
    (err : ‖z-Tree.actual o v P j‖ ≤ primary P.N)
    (w : P.N^(-alpha0) ≤ P.G.w (physicalEdge P q j))
    (h : v j ∉ P.pointBad (physicalEdge P q j) (d2 bg)) :
    0 ≤ v j ∧ ‖z.1‖ ≤ thin P.N := by
  let e := physicalEdge P q j
  obtain ⟨a,u,v₀,w₀,q₀,qq,d⟩ := small_scale rates.pn
  have st : thin P.N ≤ gap P.N ^ 2 := u.trans (v₀.trans w₀)
  have y := (norm_le_norm_sub_add z.2 (Tree.actual o v P j).2).trans
    (add_le_add ((norm_snd_le _).trans err) le_rfl)
  rw [Tree.edge_speed] at y
  have g : floorV P.N/4 ≤ (P.G.path e).q (max (v j) 0) :=
    low_q d (norm_nonneg _) (Real.sqrt_nonneg _)
      (show floorV P.N/4 ≤ ‖P.P.v e.l e.r (max (v j) 0)‖ by
        unfold e; linarith only [y,speed,rates.primary,st,q₀,qq,a])
  have b := point_weight w ht h
  have z₁ : (P.G.path e).r (max (v j) 0) ≤ thin P.N/2 := by
    apply le_of_mul_le_mul_right _ rates.high.1
    have ll := mul_le_mul_of_nonneg_left g
      (show 0 ≤ (P.G.path e).r (max (v j) 0) from norm_nonneg _)
    unfold e at *
    linarith only [ll,b,rates.point]
  have r₀ : 0 ≤ v j := by
    by_contra! m
    have l := Coarse.clock_le ht
    rw [min_eq_left m.le] at l
    have c : gap P.N*gap P.N < |v j| *(P.G.path e).q (max (v j) 0) :=
      mul_lt_mul_of_pos_right gap₁ rates.high.2.1 |>.trans_le (mul_le_mul_of_nonneg_left (by linarith only [rates.fast_enough,g]) (abs_nonneg _))
    rw [←sq] at c
    exact (not_le_of_gt c) (l.trans (z₁.trans (by linarith only [st,a])))
  have i₁ : ‖(Tree.actual o v P j).1‖ ≤ thin P.N/2 := by
    have k := Tree.edge_rad (v:=v) P o j
    rw [Tree.actual,Restore.segment,pre_cast] at k
    simp only [Tree.actual,Restore.segment,castPin,min_eq_right r₀,zero_smul,add_zero]
    exact k.trans_le z₁
  have h₁ := (norm_le_norm_sub_add z.1 (Tree.actual o v P j).1).trans
    (add_le_add ((norm_fst_le _).trans err) i₁)
  exact ⟨r₀,by linarith only [a,h₁,rates.primary]⟩
end Pivot

end
end NewtonI.Chord

