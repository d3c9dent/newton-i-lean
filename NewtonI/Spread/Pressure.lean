import NewtonI.Spread.Scene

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
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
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

open Weights
lemma adjacent_high {e : Physical.Edge A.n} (h : ¬ P.G.isolated P.L e) :
    ∃ f, e.Adj f ∧ P.N^(3/10:ℝ) < P.G.w f := by
  let U := P.G.path e
  obtain ⟨j,_,lo,hi⟩ := U.exists_bin (U.scale_lower 0 U.zero) (U.scale_upper 0 U.zero)
  have mass : 0 < P.G.wQ e j :=
    (div_pos U.initial U.ZZ).trans_le ((P.G.extra e).initial_shell lo hi)
  obtain ⟨f,a,hf⟩ := P.G.no_iso P.L h j (Or.inl mass)
  have scale : P.N^(-(1:ℝ)/3) ≤ dyad j := by
    have b : U.S ≤ dyad j := (U.scale_lower 0 U.zero).trans hi
    simpa only [U,Weights.Pulse.S,Pair.scale,P.G.same] using b
  refine ⟨f,P.adj.mp a,lt_of_le_of_lt ?_ hf⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg P.nn.le _) scale 2) (Real.rpow_nonneg P.nn.le (1-P.L.rho)))
  rw [←Real.rpow_mul_natCast P.nn.le,←Real.rpow_add P.nn]
  exact Real.rpow_le_rpow_of_exponent_le P.one (by push_cast; linarith only [Costs.rho_lt P.L])

lemma touches {f : Physical.Edge A.n} (h : f.l ∈ J₀.verts ∨ f.r ∈ J₀.verts)
    (stop : Halt P bg J₀) (w : P.N^(3/10:ℝ) < P.G.w f) : key f ∈ J₀.edgeSet := by
  have g : P.N^seedEta bg < P.eventW (key f) := by
    rw [eventW,Trial.label,edge_key]
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le P.one (Speed.eta_small bg)) w
  rw [key] at g ⊢
  rcases h with x|x
  · exact Classical.byContradiction fun u => stop _ (.inl ⟨_,x,_,f.ne,u,g,rfl⟩)
  rw [Sym2.eq_swap] at g ⊢
  exact Classical.byContradiction fun u => stop _ (.inl ⟨_,x,_,f.ne.symm,u,g,rfl⟩)

lemma pressured (weak₀ : weak P e₀) (s : P.Stopped)
    (m : e₀ ∈ J₀.edgeSet) (stop : Halt P bg J₀) :
    ∃ f ∈ J₀.edgeSet, f ≠ e₀ ∧ P.eventW e₀ < P.eventW f ∧ P.N^(3/10:ℝ) < P.eventW f := by
  have d : ¬e₀.IsDiag := (Trial.Complete _).not_isDiag_of_mem_edgeSet (J₀.edgeSet_subset m)
  have key₀ : key (P.label e₀) = e₀ := edge_spec P.thre d
  have g : J₀.Adj (P.label e₀).l (P.label e₀).r :=
    Subgraph.mem_edgeSet.mp (key₀.symm ▸ m : key (P.label e₀) ∈ J₀.edgeSet)
  obtain ⟨f,h,v⟩ := adjacent_high weak₀.1
  have adj : f.l ∈ J₀.verts ∨ f.r ∈ J₀.verts := by
    rcases h.2 with (a|a)|(a|a)
    · exact .inl (a ▸ J₀.edge_vert g)
    · exact .inr (a ▸ J₀.edge_vert g)
    · exact .inl (a ▸ J₀.edge_vert g.symm)
    · exact .inr (a ▸ J₀.edge_vert g.symm)
  refine ⟨key f,touches adj stop v,fun e => h.1 (key_injective (key₀.trans e.symm)),?_⟩
  have low : P.eventW e₀ < P.N^(2*P.L.lam) :=
    lt_of_not_ge (fun u => weak₀.1 ((P.proposition_local s).large _ u))
  have u : P.L.lam < 10^(-8:ℤ) := P.L.hlam_lt
  norm_num at u
  have e : P.eventW (key f) = P.G.w f := by rw [eventW,Trial.label,edge_key]
  rw [e]
  exact ⟨(low.trans_le (Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [u]))).trans v,v⟩


end
end NewtonI.Spread

