import NewtonI.Spread.Maximum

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

lemma saving (u : Numbers bg k a₁ b₁) : a₁ ≤ lam bg ∧ 2*a₁+13*seedTau bg ≤ b₁ := by
  obtain ⟨ap,bp,m,_,v⟩ := u.range
  have r : k = Sync.size (Gcut bg) b₁ ∧ b₁ ≤ lam bg := by
    rcases u with ⟨rfl,rfl,rfl⟩|⟨i,hi,j,hj,rfl,rfl,rfl⟩
    · exact ⟨rfl,by unfold bCyc; linarith only [lam_pos bg]⟩
    obtain ⟨_,_,_,_,h,_⟩ := (pinLimits bg).tests i hi j hj
    exact ⟨rfl,by linarith only [h,lam_pos bg]⟩
  have a : 1 ≤ (k:ℝ)*b₁ := by
    rw [r.1,Sync.size]
    refine le_trans ?_ ((div_le_iff₀ bp).mp (Nat.le_ceil _))
    have l := one_le_pow₀ (show 1 ≤ (Gcut bg:ℝ)+1 by simp) (n:=2)
    linarith
  have y : a₁ ≤ 1/100*b₁ := by
    refine (le_mul_of_one_le_right ap.le a).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (v.trans (Count.small_alpha bg)) bp.le
  unfold seedTau
  constructor <;> linarith only [m,y,bp,r.2]

lemma lam_budget (bg : Background) : 1000 * (lam bg * ((Gcut bg:ℝ)+1)) ≤ mu₁ := by
  have t := (star_gap bg).le.trans (min_le_left ..)
  have s := le_max_right (zeta bg) (lamStar bg)
  have f := mul_le_mul_of_nonneg_left s (show 0 ≤ (10:ℝ)^6 * ((Gcut bg:ℝ)+1)^2 by positivity)
  have m := mul_le_mul_of_nonneg_left
    (le_self_pow₀ (show 1 ≤ (Gcut bg:ℝ)+1 by simp) (by decide : (2:ℕ) ≠ 0)) (lam_pos bg).le
  unfold lamStar at f
  linarith only [f.trans t,m,mul_nonneg (lam_pos bg).le (sq_nonneg ((Gcut bg:ℝ)+1))]

lemma multiple_saving (t : Pass bg h₀ H) (u : a₁ ≤ lam bg) :
    Seed.rate bg t.cut < mu₁ - seedTau bg ∧
    negativeAllowance bg + 2*a₁ + 13*seedTau bg +
      12*Seed.rate bg t.cut * insideCost t.q t.J ≤ mu₁ := by
  have c : (insideCost t.q t.J:ℝ) ≤ 2 * (Gcut bg:ℝ) := by
    exact_mod_cast (show insideCost t.q t.J ≤ 2 * Gcut bg from VelocityTest.inside_le t)
  have r := (rate_band bg t.cut).2
  have s := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) (insideCost t.q t.J))
  have l := mul_le_mul_of_nonneg_left c (lam_pos bg).le
  constructor <;> linarith only [s,l,r,u,lam_budget bg,lam_room bg,
    lam_pos bg,Speed.neg_le bg,Speed.tau_nu bg,nu_small bg]


end
end NewtonI.Spread

