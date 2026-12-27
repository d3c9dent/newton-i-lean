import NewtonI.Spread.Scaled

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

lemma from_source [Short B] (h : Plain.Venue X E ch Mp C₀ C a₀) (s : Spending ch a₀ B L A.n)
    (field : Coarse.Field A B L) (back : a₀ = B.Tbar)
    (p : 0 ≤ a₁) (small : a₁ ≤ lam bg) :
    SourceMajor X ch Mp C₀ C a₀ t₁ m₀ (spreadBid b₀ t₁ M a₁) tm
      (payment ch t₁ tm a₀ a₁ M B L) := by
  intro P z eq pic
  have gate := pic.gate
  change Live t₁ M ∧ Maximal (X P.P.x) (subgraph t₁) M at gate
  rw [eq] at gate
  obtain ⟨⟨clear,low,hi⟩,peak⟩ := gate
  have m := h.matched
  have pre := pic.us.toPrefixOK
  have x := s.supply m h.scale pre pic.seen.back
  have r := (pre.word pre h.tuned m).tl
  have l := Tree.observe_light h.cal.speed pre
  let F := priceData A bg ch a₀
  have exp : Exposure P ch C₀ F := ⟨pre,m,r,l,pic.seen.back,rfl,x⟩
  have a := align field m back pic clear
  have b := scaled s x p small low
  have k := gates_of bg A.b x.big.rad B L
  have n := s.thin m P pre.choice
  have c : ∀ i, (z.1 i).1 ∈ B.interval := fun i => Icc_subset_Icc_right a.end_time (a.clocks i)
  change power A.n (discount t₁ M a₁) *
    omittedIntegral t₁.q (X P.P.x).eventμ (matching (X P.P.x) t₁ a₁) (observedTimes z.1) ≤ _
  rw [eq]
  have u := sum_room s p small
  refine mul_le_mul_right (payout (p₁:=seat tm) (R:=roomR bg A.b) exp
    (pic.seen.back.trans back) field.time.symm b k c ?_) _
  exact fun _ y e => billable a n pic.us pre.stop r l pic.guard.2.1 pic.reg.script peak low hi
    (zero_lt_one.trans_le u.1) (zero_le_one.trans (tests_one bg h₀)) u.2.1 y e

lemma rates_fit (w : Supply (priceData A bg ch a₀)) (q : Trial A) (t : Pass bg h₀ H)
    (clear : Speed.Clear t) (j : Core t.q t.J) :
    Fits A.n (ceilingR (priceData A bg ch a₀)) A.T a₀ (volumeFee (priceData A bg ch a₀) (capD A))
      (fees q ch a₀ t ∅ j.val).bill := by
  have h := Tree.box_small q.one (rate_band bg t.cut)
  have k := h.2.trans (Real.rpow_le_one_of_one_le_of_nonpos q.one (by norm_num))
  have e : fees q ch a₀ t ∅ j.val = Tree.ordinaryPrice q (priceData A bg ch a₀) t.q (Seed.rate bg t.cut) j.val :=
    ite_eq_right (clear j)
  rw [e]
  exact fits_bill w rfl h.1 k q t.q j.val

lemma settle (p : 1 ≤ (A.n:ℝ)) (a₁ M : ℝ)
    (t : Pass bg h₀ H) {K : ℝ≥0∞} (h : K ≤ power A.n (seedTau bg)) :
    power A.n (discount t M a₁) *
      (K * ENNReal.ofReal ((A.n:ℝ)^(2*a₁) * tolerance A.n M (seedTau bg)^2)) ≤ power A.n (target t) := by
  have n₀ := zero_lt_one.trans_le p
  have u : ENNReal.ofReal ((A.n:ℝ)^(2*a₁) * tolerance A.n M (seedTau bg)^2) ≤
      power A.n (2*a₁ + (-1+M+2*seedTau bg)) := by
    unfold FirstEquality.power
    rw [Real.rpow_add n₀]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (risk_small p M)
      (Real.rpow_nonneg n₀.le _))
  refine (mul_le_mul_right (mul_le_mul' h u) _).trans_eq ?_
  rw [←power_plus n₀,←power_plus n₀]
  congr 1
  unfold discount Seed.target
  ring


end
end NewtonI.Spread



