import NewtonI.Spread.Major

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

lemma inside_price [Short B] (h : Plain.Venue X E ch Mp C₀ C a₀)
    (s : Spending ch a₀ B data.field A.n)
    (p : 0 ≤ a₁) (t : Pass bg h₀ H) (tm : Timer t) (M : ℝ)
    (clear : Speed.Clear t) (sz : (subgraph t).edgeSet.ncard ≤ seedLimit bg)
    (u : PrefixOK Q ch C₀) (back : Q.P.a.a = a₀) :
    Seed.localCost Q ch a₀ t (payment ch t tm a₀ a₁ M B data.field) ≤ power A.n (Seed.target t) := by
  let F := priceData A bg ch a₀
  have r : Supply F := s.supply h.matched h.scale u back
  have cap := gates_of bg A.b r.big.rad B data.field
  have o : 1 ≤ F.N := Q.one
  have a := tests_one bg h₀
  have y := Real.one_le_rpow o (show 0 ≤ 2*a₁ by positivity)
  let ρ (j : Core t.q t.J) := (fees Q ch a₀ t ∅ j.val).bill
  have z := Layout.group_estimate (h:=actualLayout (seat tm)) (ρ:=ρ)
    (U:=tolerance A.n M (seedTau bg)) (k:=heightCap bg) data r.big
    ((by norm_num : (1:ℝ) ≤ 6).trans cap.high)
    (show 0 ≤ roomR bg A.b by
      unfold roomR
      linarith only [price_one bg A.b,bg.hM])
    (Route.inside_size (a:=t) sz) cap.size (volumeFee_le r (Tree.capD_pos A).le).2.1 y
    (show 1 ≤ 2*trials (Tree.scaleRange bg h₀) by linarith)
    (fun i => (fees Q ch a₀ t ∅ i.val).target)
    (fun i => (fees Q ch a₀ t ∅ i.val).fin) (rates_fit r Q t clear)
  unfold Seed.localCost integrate payment
  rw [lintegral_const_mul' (power A.n (discount t M a₁)) _ (show power A.n (discount t M a₁) ≠ ⊤ from ENNReal.ofReal_ne_top)]
  exact (mul_le_mul_right z _).trans (settle Q.one a₁ M t (s.cap h.matched h.scale).1)

theorem priced [Short B] (h : Plain.Venue X E ch Mp C₀ C a₀)
    (s : Spending ch a₀ B data.field A.n)
    (field : Coarse.Field A B data.field) (back : a₀ = B.Tbar)
    (p : 0 ≤ a₁) (small : a₁ ≤ lam bg) (t : Pass bg h₀ H) (d : Badge A t) (M : ℝ) :
    Sourced X ch Mp C₀ C a₀ t d (spreadBid b₀ t M a₁) := by
  refine ⟨Seed.start t,payment ch t (Seed.start t) a₀ a₁ M B data.field,payment_m,
    from_source h s field back p small,?_⟩
  intro Q v _ us r S _ live
  rcases S.eq_empty_or_nonempty with e|⟨y,m⟩
  · simp [e,Seed.localCost,integrate]
  obtain ⟨P,z,eq,pic,_⟩ := live y m
  have g := pic.gate
  change Live t M ∧ _ at g
  refine le_trans ?_ (inside_price h s p t (Seed.start t) M g.1.1 pic.guard.2.2.2 us.toPrefixOK r.back)
  exact lintegral_mono fun x => by by_cases m : x ∈ S <;> simp [m]


end
end NewtonI.Spread




