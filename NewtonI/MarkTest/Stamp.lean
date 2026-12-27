import NewtonI.Confirm.Point

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Paper
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500


open CoulombR3.Section3.Spread
open CoulombR3.Section3.TwoChords.Residence (base thick thin reserve trace_reward)
open CoulombR3.Section3.TwoChords.Paper (speed scaleFee scaleFee_le speed_pos tall_two
  wide_price bound_q bridge_point driftRadius reach_estimates)
open CoulombR3.Section3.Lag (box box_mem)
open CoulombR3.Section3.Coordinates.Replay
open NewtonI.Anchor (wallet mu₀ iota)
open NewtonI.Seed (mu₁)
open NewtonI.Timing
open NewtonI.Tree (PriceData priceData ceilingR capD floorCoeff)
open NewtonI.Spread (Exposure volumeFee Supply)
open scoped Sym2
variable {B : Coarse.Kit} {L : RoughSpatialField}
   {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z₀ : Fin A.n}
   {n k l : ℕ} {s t p q Q H W a b c d C R K N M E T u v δ μ θ : ℝ}
   {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {α β γ w₀ : ℝ≥0∞}
   {z z' : PhasePoint} {j₀ : RoughPin} {a₀ b₀ D C₀ : ℝ}
   {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}
   {ch : FixedChoice bg err h₀} {F : PriceData}


/-- An upper box, the true scale test and the price attached to the
same mark. The box can concern either orientation of the edge. -/
structure Stamp (P : Trial A) (i j : Fin A.n) (N R H K p q : ℝ)
    (z : PhasePoint) (w : ℝ≥0∞) : Prop where
  test : Residence.Test P i j K p q
  pos : Limited N p
  vel : Limited N q
  low : N^(-(1/3:ℝ)) ≤ q
  cap : q ≤ tall R
  order : p ≤ K*q
  box : z ∈ box (K*p) (K*q)
  cost : w ≤ ENNReal.ofReal (H/(p^3*q))

lemma Stamp.make (y : Point N R H p q j₀ w₀) (z : Residence.Test P i j K p q)
    (k : R+4 ≤ K) : Stamp P i j N R H K p q j₀.2 w₀ := by
  have x := z.positive
  have v := z.speed
  obtain ⟨a,b⟩ := box_mem.mp y.box
  refine ⟨z,y.pos,y.vel,y.low,y.cap,y.order.trans ?_,box_mem.mpr ⟨a.trans ?_,b.trans ?_⟩,y.bound⟩
  all_goals gcongr

lemma Stamp.swap (y : Stamp P i j N R H K p q z w₀) : Stamp P j i N R H K p q z w₀ :=
  {y with test := y.test.swap}

lemma Stamp.sign (y : Stamp P i j N R H K p q z w₀)
    (a : z' = z ∨ z' = -z) : Stamp P i j N R H K p q z' w₀ := by
  rcases a with rfl|rfl
  · exact y
  exact {y with box := by simpa [box_mem] using y.box}

structure Reading (P : Trial A) (i j : Fin A.n) (H K p q : ℝ)
    (z : PhasePoint) (w : ℝ≥0∞) : Prop where
  test : Residence.Test P i j K p q
  order : p ≤ K*q
  box : z ∈ box (K*p) (K*q)
  cost : w ≤ ENNReal.ofReal H * ENNReal.ofReal ((p^3*q)⁻¹)

lemma Stamp.pick (v : Stamp P i j N R H K p q z w₀)
    (pn : 1 ≤ N) (r : 1 ≤ R) (k : 1 ≤ K) (c : 0 ≤ H) :
    ∃ f : PairBin N, Reading P i j H (scaleFee R K) (px f) (speed f) z w₀ := by
  obtain ⟨x,a,b⟩ := locate pn v.pos
  obtain ⟨y,d,e⟩ := locate pn v.vel
  let f : PairBin N := (x,y)
  have s := zero_lt_one.trans_le pn
  have u : 0 < px f := bin_pos s _
  have t : 0 < speed f := speed_pos s _
  have l : speed f ≤ q := (min_le_left ..).trans d
  have b' : p ≤ tall R * px f := b.trans (mul_le_mul_of_nonneg_right (tall_two r) u.le)
  have e' : q ≤ tall R * speed f := by
    unfold CoulombR3.Section3.TwoChords.Paper.speed;rw [mul_min_of_nonneg _ _ (show 0 ≤ tall R by linarith [tall_two r]),mul_one]
    exact le_min (e.trans (mul_le_mul_of_nonneg_right (tall_two r) (bin_pos s y).le)) v.cap
  have pv : K*p ≤ scaleFee R K*px f := (mul_le_mul_of_nonneg_left
    b' (by linarith : 0 ≤ K)).trans_eq (by unfold scaleFee;ring)
  have qv : K*q ≤ scaleFee R K*speed f := (mul_le_mul_of_nonneg_left
    e' (by linarith : 0 ≤ K)).trans_eq (by unfold scaleFee;ring)
  obtain ⟨t₀,h₀,pp,qq,raw⟩ := v.test.time
  obtain ⟨m,n⟩ := box_mem.mp v.box
  have qs : 0 ≤ P.P.qAt i j t₀ := Pair.q_nonneg A.n (P.P.y i j t₀) (P.P.v i j t₀)
  refine ⟨f,⟨u,t,v.test.above.trans qv,t₀,h₀,pp.trans pv,
    (l.trans qq).trans (mul_le_mul_of_nonneg_right (scaleFee_le r k) qs),raw.trans qv⟩,
    a.trans (v.order.trans qv),box_mem.mpr ⟨m.trans pv,n.trans qv⟩,v.cost.trans ?_⟩
  rw [←ENNReal.ofReal_mul c,←div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  have g : px f ≤ p := a
  have q₁ := v.test.speed
  have p₁ := v.test.positive
  gcongr

lemma permit (z₀ : Stamp P i j A.n R H K p q z w₀) (pn : 1 ≤ (A.n:ℝ)) (r : 1 ≤ R)
    (k : 1 ≤ K) (c : 0 ≤ H) : Permit P i j (scaleFee R K) z w₀ (ENNReal.ofReal H) := by
  obtain ⟨f,m,g,e,s⟩ := z₀.pick pn r k c
  exact ⟨f,m,g,by rw [atom,indicator_of_mem e];exact s⟩

lemma Permit.swap (x : Permit P i j K z w₀ α) : Permit P j i K (-z) w₀ α := by
  obtain ⟨f,h,k,a⟩ := x
  refine ⟨f,h.swap,k,?_⟩
  simpa [atom,Set.indicator,box_mem] using a

lemma Permit.weigh {u h : ℝ≥0∞} (x : Permit P i j K z w₀ α) (g : u*α ≤ h) :
    Permit P i j K z (u*w₀) h := by
  obtain ⟨f,z,k,b⟩ := x
  refine ⟨f,z,k,(mul_le_mul' le_rfl b).trans ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul' g le_rfl

end
end NewtonI.TwoChords.Paper

