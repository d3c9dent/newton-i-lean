import NewtonI.Spread.Spending

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace NewtonI.Spread
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph
open CoulombR3.Section2.Sync FirstEquality Specification
open CoulombR3.Section3.Spread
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
  {tree : G.IsTree} {o u v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine CoulombR3.Section3.Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times A.n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full A.n} {G₀ : ℝ}
variable {pair : a.J.verts × a.J.verts}


variable {b u₁ u₂ v₁ v₂ : ℝ} {i j l p : ℕ} {u' v' : ℝ≥0∞}

open NewtonI.Tree (PriceData priceData ceilingR floorCoeff boost capD rangeX)
open CoulombR3.Section3.Spread (count)
variable {F : PriceData}
open NewtonI.Seed
open FirstEquality (power)
open NewtonI.Speed (Maximal)
variable {X : Tree.Sample A.n → Trial A} {σ : Passage.Arc.Parameters} {a₁ b₁ M₁ : ℝ}
  {t₁ : Pass bg h₀ H} {tm : Timer t₁} {z₀ : TreeVolume.Config (Ed t₁.q)}
  {m₀ : Badge A t₁} {r₁ : Bid A t₁.q} {y₀ : Tree.Sample A.n}
  {b₀ : Stop.Known X (qChoice bg err h₀) σ}

open NewtonI.Coordinates
variable {v : TreeVolume.Times t₁.q} {E : Set (Tree.Sample A.n)}

lemma supply_of (h : F.Sound) (t : tall (ceilingR F) ≤ F.N^(3:ℝ)) : Supply F := by
  have o : 1 ≤ F.N := by linarith only [h.n]
  have n := zero_lt_one.trans_le o
  refine ⟨h,h.n,inv_pos.mpr (Real.rpow_pos_of_pos n _),
    h.radius.trans (le_add_of_nonneg_right (sq_nonneg _)),?_,t,h.back,h.short,h.a0⟩
  rw [le_div_iff₀ n,←Real.rpow_add_one n.ne',floorCoeff,←Real.rpow_neg n.le]
  exact Real.rpow_le_rpow_of_exponent_le o (by linarith only [h.shallow])

lemma Spending.supply (f : Spending ch a₀ B L A.n) (m : Physical.Matches bg A A.n)
    (eq : A.b = (qChoice bg err h₀).b A.n) (u : PrefixOK P ch C₀) (s : P.P.a.a = a₀) :
    Supply (priceData A bg ch a₀) := by
  have h := Tree.Trial_price_sound u m
  rw [s] at h
  exact supply_of h (f.cap m eq).2

lemma sum_room (f : Spending ch a₀ B L n) (a : 0 ≤ a₁) (u : a₁ ≤ lam bg) :
    1 ≤ (n:ℝ)^(2*a₁) ∧ (n:ℝ)^(2*a₁) * trials (Tree.scaleRange bg h₀) ≤ (n:ℝ)^(3*lam bg)
    ∧ (n:ℝ)^(3*lam bg) ≤ n := by
  have h : 1 ≤ (n:ℝ) := by linarith only [f.big]
  have p := zero_lt_one.trans_le h
  refine ⟨Real.one_le_rpow h (by positivity),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left f.tests (Real.rpow_nonneg p.le _)).trans ?_
    rw [←Real.rpow_add p]
    exact Real.rpow_le_rpow_of_exponent_le h (by linarith)
  · have b := lam_small bg
    norm_num at b
    exact (Real.rpow_le_rpow_of_exponent_le h (show 3*lam bg ≤ 1 by linarith)).trans_eq
      (Real.rpow_one _)

lemma scaled (f : Spending ch a₀ B L A.n) (s : Supply (priceData A bg ch a₀))
    (a : 0 ≤ a₁) (u : a₁ ≤ lam bg) (low : seedEta bg ≤ M) :
    Layout.Scaled A.n (ceilingR (priceData A bg ch a₀))
      (volumeFee (priceData A bg ch a₀) (capD A)) (trials (Tree.scaleRange bg h₀))
      ((A.n:ℝ)^(2*a₁)) (tolerance A.n M (seedTau bg)) (closeFee bg A.b) := by
  have o : 1 ≤ (A.n:ℝ) := by linarith only [f.big]
  have p := tests_one bg h₀
  obtain ⟨y,v,l⟩ := sum_room f a u
  exact ⟨f.big,s.big.rad,(volumeFee_le s (Tree.capD_pos A).le).2.1,p,v.trans l,y,
    (le_mul_of_one_le_right (zero_le_one.trans y) p).trans (v.trans l),
    risk o ((seedEta_pos bg).le.trans low) (seedTau_pos bg).le,close_nn bg A.b⟩

def payment (ch : FixedChoice bg err h₀) (t : Pass bg h₀ H) (tm : Timer t)
    (a₀ a₁ M : ℝ) (B : Coarse.Kit) (L : RoughSpatialField) :=
  let F := priceData A bg ch a₀
  fun y => power A.n (discount t M a₁) *
    value (A:=A) (seat tm) B L F (capC A bg B L F) (roomR bg A.b)
      (trials (Tree.scaleRange bg h₀)) ((A.n:ℝ)^(2*a₁)) (tolerance A.n M (seedTau bg)) y

lemma payment_m [Short B] :
    Measurable (payment ch t₁ tm a₀ a₁ M B L) := measurable_const.mul value_m


end
end NewtonI.Spread
