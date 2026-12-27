import NewtonI.MarkTest.Physical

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


open CoulombR3.Section3.Spread hiding wave timeCharge loose side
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



open NewtonI.Tree (boost boost_pos compare_free)
open CoulombR3.Section3.TreeVolume.Kick (cast_sub)
open NewtonI.Spread (volumeFee_le)
variable (s₀ : Exposure P ch C₀ F) (ne : i ≠ j) (ht : t ≤ P.P.s)

open CoulombR3.Section3.Coordinates.Range (Branch)
open CoulombR3.Section3.Specification (Route)
open NewtonI.Spread (timeCharge loose side wave)
open CoulombR3.Section3.VelocityTest (code)
open FirstEquality (power)
variable {D₁ : Full A.n} {r : CoulombR3.Section3.Coordinates.Range}
    {a₁ : Route r D₁} {pair : a₁.J.verts × a₁.J.verts}
def exponent (bg : Physical.Background) (μ : ℝ) := -1+12*μ+4*alpha bg

lemma weighted {H M : ℝ} (h : (n:ℝ)^(-(4*alpha bg)) ≤ M) (hp : 0 ≤ H) (pn : 0 < (n:ℝ)) :
    ENNReal.ofReal (M⁻¹*(n:ℝ)⁻¹)*ENNReal.ofReal ((n:ℝ)^(12*μ)*H) ≤
      power n (exponent bg μ)*ENNReal.ofReal H := by
  have m := (Real.rpow_pos_of_pos pn _).trans_le h
  have u := inv_anti₀ (by positivity) h
  rw [Real.rpow_neg pn.le,inv_inv] at u
  rw [FirstEquality.power,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)⁻¹))
    (by positivity : 0 ≤ (n:ℝ)^(12*μ)*H)).trans_eq ?_
  rw [exponent,Real.rpow_add pn,Real.rpow_add pn,Real.rpow_neg_one]
  ring

def cost (A : Cover.Family) (F : PriceData) (bg : Physical.Background) (μ : ℝ) :=
  power A.n (exponent bg μ) * trunk A F

lemma Permit.reduce (x : Permit P i j K z w₀ α) (g : β ≤ w₀) : Permit P i j K z β α := by
  obtain ⟨f,y,u,v⟩ := x
  exact ⟨f,y,u,g.trans v⟩

lemma inbound (x : Residence.Admit B P μ i X) (y : Residence.Admit B P μ j Y)
    (u : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖(X t - Y t) - Restore.segment P i j t‖ ≤ 2*thick μ P.N := by
  rw [Restore.segment,cast_sub,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (x.close t u) (y.close t u))

include s₀ in
theorem chord (r₁ : Residence.Room bg P μ)
    (v : loose a₁ pair) (nz : timeCharge P a₁ pair t ≠ 0)
    (he : key e = side a₁ pair)
    (low : P.N^(-(4*alpha bg)) ≤ P.eventW (side a₁ pair))
    (small : P.G.w e ≤ P.N^μ)
    (x : Residence.Admit B P μ (code a₁ pair.1) X)
    (y : Residence.Admit B P μ (code a₁ pair.2) Y)
    (u : t ∈ Icc (-B.Tbar) P.P.s) :
    Permit P (code a₁ pair.1) (code a₁ pair.2) (zoom F)
      (X t - Y t) (timeCharge P a₁ pair t) (cost A F bg μ) := by
  have s := s₀.supply
  obtain ⟨w,m,g⟩ := physical_fee s₀ v nz
  have h : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le u.2 P.P.origin⟩
  have l : base μ P.N ≤ ‖(raw P (code a₁ pair.1) (code a₁ pair.2) t).1‖ :=
    (r₁.trace_min small h).trans_eq
      (Residence.transport P he (max t 0)).1.symm
  have p := zero_le_one.trans (volumeFee_le s (Tree.capD_pos A).le).2.1
  have z := expanded m (original s₀ v.ne u.2) P.one r₁.pos.le r₁.small_error l
    (inbound x y u) p s.big.rad (opened s).2.2.1
  rw [s₀.size] at g
  have f := permit z P.one s.big.rad (opened s).1 (mul_nonneg (Real.rpow_nonneg P.nn.le _) p)
  exact (f.weigh (weighted (bg:=bg) (n:=A.n) low p P.nn)).reduce g


end
end NewtonI.TwoChords.Paper
