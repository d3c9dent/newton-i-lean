import CoulombR3.Section3.MarkedStamp
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment
open Spread VelocityTest Anchor Reduction Coordinates


variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

variable {z z' : PhasePoint} {a₀ b₀ bM W' J₁ d' η : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {o : Option (LocalEdge P)}
    {w₀ : ℝ≥0∞} {j₀ : RoughPin}
open Residence
namespace Paper

def speed (i : PairBin N) := min (qx i) 1

lemma speed_pos (pn : 0 < N) (i : PairBin N) : 0 < speed i :=
  lt_min (bin_pos pn i.2) one_pos

lemma speed_top (i : PairBin N) : speed i ≤ 1 := min_le_right ..

def scaleFee (R K : ℝ) := tall R * K

lemma tall_two (r : 1 ≤ R) : 2 ≤ tall R := by unfold tall; nlinarith

lemma scaleFee_le (r : 1 ≤ R) (k : 1 ≤ K) : K ≤ scaleFee R K :=
  le_mul_of_one_le_left (by linarith) (by linarith [tall_two r])

structure Reading (P : GroupSystem n) (i j : Fin n) (H K p q : ℝ)
    (z : PhasePoint) (w : ℝ≥0∞) : Prop where
  test : Residence.Test P i j K p q
  order : p ≤ K*q
  box : z ∈ Lag.box (K*p) (K*q)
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
    unfold speed;rw [mul_min_of_nonneg _ _ (show 0 ≤ tall R by linarith [tall_two r]),mul_one]
    exact le_min (e.trans (mul_le_mul_of_nonneg_right (tall_two r) (bin_pos s y).le)) v.cap
  have pv : K*p ≤ scaleFee R K*px f := (mul_le_mul_of_nonneg_left
    b' (by linarith : 0 ≤ K)).trans_eq (by unfold scaleFee;ring)
  have qv : K*q ≤ scaleFee R K*speed f := (mul_le_mul_of_nonneg_left
    e' (by linarith : 0 ≤ K)).trans_eq (by unfold scaleFee;ring)
  obtain ⟨t₀,h₀,pp,qq,raw⟩ := v.test.time
  obtain ⟨m,n⟩ := Lag.box_mem.mp v.box
  have qs : 0 ≤ P.qScale i j t₀ := by unfold GroupSystem.qScale GroupSystem.r; positivity
  refine ⟨f,⟨u,t,v.test.above.trans qv,t₀,h₀,pp.trans pv,
    (l.trans qq).trans (mul_le_mul_of_nonneg_right (scaleFee_le r k) qs),raw.trans qv⟩,
    a.trans (v.order.trans qv),Lag.box_mem.mpr ⟨m.trans pv,n.trans qv⟩,v.cost.trans ?_⟩
  rw [←ENNReal.ofReal_mul c,←div_eq_mul_inv]
  apply ENNReal.ofReal_le_ofReal
  have g : px f ≤ p := a
  have q₁ := v.test.speed
  have p₁ := v.test.positive
  gcongr

end Paper

end
end CoulombR3.Section3.TwoChords
