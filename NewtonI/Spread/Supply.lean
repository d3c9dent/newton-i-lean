import NewtonI.Spread.ChordRate
import NewtonI.Spread.Conditional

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

open NewtonI.Physical NewtonI.Physical.Trial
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


open NewtonI.Tree
variable {F : PriceData} {T c A₀ H₁ W₁ D₁ : ℝ} {ρ σ : RoughPin → ℝ≥0∞}

lemma widen_fits (o : Sample N c R T a₀ A₀) (g : Fits N R T a₀ H₁ ρ)
    (w : R ≤ W) (m : 0 ≤ M) (h : M*H₁ ≤ D₁)
    (b : ∀ j, σ j ≤ ENNReal.ofReal M * ρ j) : Fits N W T a₀ D₁ σ := by
  intro j nz
  have nz' : ρ j ≠ 0 := by
    intro e
    apply nz
    exact nonpos_iff_eq_zero.mp ((b j).trans (by rw [e,mul_zero]))
  obtain ⟨u,p,q,x⟩ := g j nz'
  obtain ⟨xp,xq⟩ := CoulombR3.Section3.Lag.box_mem.mp x.box
  have pp : 0 < p := (Real.rpow_pos_of_pos o.pn _).trans_le x.pos.1
  have qp : 0 < q := (Real.rpow_pos_of_pos o.pn _).trans_le x.low
  refine ⟨u,p,q,x.pos,x.vel,x.low,x.cap.trans ?_,x.order.trans ?_,
    CoulombR3.Section3.Lag.box_mem.mpr ⟨xp.trans ?_,xq.trans ?_⟩,(b j).trans ?_⟩
  · unfold tall
    have := o.rad
    gcongr
  · gcongr
  · gcongr
  · gcongr
  refine (mul_le_mul_right x.bound _).trans ?_
  rw [←ENNReal.ofReal_mul m,←mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h (by positivity))

def volumeFee (F : PriceData) (M : ℝ) :=
  (1+F.b^2)^8 * boost F M * fee F.N F.T F.a F.A₀ (ceilingR F) + fee F.N F.T F.a F.A₀ F.R

structure Supply (F : PriceData) : Prop where
  basic : F.Sound
  big : Sample F.N (floorCoeff F) (ceilingR F) F.T F.a F.A₀

lemma Supply.small (s : Supply F) : Sample F.N (floorCoeff F) F.R F.T F.a F.A₀ := by
  refine {s.big with rad := s.basic.radius, fits := le_trans ?_ s.big.fits}
  have := s.basic.radius
  have w : F.R ≤ ceilingR F := le_add_of_nonneg_right (sq_nonneg _)
  unfold tall
  gcongr

lemma volumeFee_le (s : Supply F) (m : 0 ≤ M) :
    boost F M * fee F.N F.T F.a F.A₀ (ceilingR F) ≤ volumeFee F M ∧
    1 ≤ volumeFee F M ∧ fee F.N F.T F.a F.A₀ F.R ≤ volumeFee F M := by
  have p := boost_pos s.basic m
  have k := s.big.paid
  have v := s.small.paid
  have r : 1 ≤ (1+F.b^2)^8 := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  have y : 0 ≤ (1+F.b^2)^8 * boost F M * fee F.N F.T F.a F.A₀ (ceilingR F) :=
    mul_nonneg (mul_nonneg (by positivity) p.le) (by linarith)
  unfold volumeFee
  refine ⟨?_,v.trans (le_add_of_nonneg_left y),le_add_of_nonneg_left y⟩
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left p.le r) (by linarith)).trans
    (le_add_of_nonneg_right (by linarith))

lemma fits_ordinary (s : Supply F) (m : 0 ≤ M) {D : ℝ → ℝ}
    (u : ∀ t ∈ Ioc 0 F.T, 0 ≤ D t ∧ D t ≤ M) :
    Fits F.N (ceilingR F) F.T F.a (volumeFee F M) (F.ordinary D) :=
  widen_fits s.big s.big.basic le_rfl (boost_pos s.basic m).le
    (volumeFee_le s m).1 (compare_free s.basic m u)

lemma fits_bridge (s : Supply F) (m : 0 ≤ M) (p : F.N⁻¹ ≤ boxScaleP0 F.N d)
    (h : boxScaleP0 F.N d ≤ 1) :
    Fits F.N (ceilingR F) F.T F.a (volumeFee F M) (bridgeRate F d) :=
  widen_fits s.small (s.small.lost p h) (le_add_of_nonneg_right (sq_nonneg _))
    zero_le_one (by rw [one_mul]; exact (volumeFee_le s m).2.2)
    (fun _ => by rw [ENNReal.ofReal_one,one_mul]; exact le_rfl)

lemma fits_bill (s : Supply F) (ht : F.T = A.T) (p : F.N⁻¹ ≤ boxScaleP0 F.N d)
    (h : boxScaleP0 F.N d ≤ 1) (Q : Trial A) (q : Branch H) (i : Ed q) :
    Fits F.N (ceilingR F) F.T F.a (volumeFee F (capD A))
      (ordinaryPrice Q F q d i).bill := by
  simp only [ordinaryPrice]
  split
  · exact fits_bridge s (capD_pos A).le p h
  apply fits_ordinary s (capD_pos A).le
  intro t h
  rw [ht] at h
  refine ⟨?_,bonus_upper Q _ _ h⟩
  rw [bonus,indicator_of_mem h]
  exact mul_nonneg (by norm_num) (bonus_nn ..)

end
end NewtonI.Spread
