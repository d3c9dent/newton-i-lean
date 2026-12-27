import NewtonI.Spread.Supply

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

structure Exposure (P : Trial A) (ch : FixedChoice bg err h₀) (C₀ : ℝ) (F : PriceData) : Prop where
  pre : NewtonI.Coordinates.PrefixOK P ch C₀
  matchA : Physical.Matches bg A A.n
  trace : P.traceSize
  light : P.light
  back : P.P.a.a = F.a
  data : F = priceData A bg ch F.a
  supply : Supply F

lemma Exposure.size (g : Exposure P ch C₀ F) : F.N = P.N := by rw [g.data]; rfl
lemma Exposure.stop (g : Exposure P ch C₀ F) : F.T = A.T := by rw [g.data]; rfl
lemma Exposure.rad (g : Exposure P ch C₀ F) : F.b = A.b := by rw [g.data]; rfl

def wave (P : Trial A) (a : Route r H) (w : a.J.verts × a.J.verts) (t : ℝ) :=
  Restore.segment P (code a w.1) (code a w.2) t

lemma Support_of_hit (nz : timeCharge P a pair t ≠ 0) :
    t ∈ edgeSupport P (P.label (side a pair)) := by
  let e := P.label (side a pair)
  have g := (P.G.path e).zero
  have k := (P.G.path e).dd
  have h : t ∈ Icc (-(P.G.path e).d) 0 ∨ t ∈ Ioc 0 (P.G.path e).s := by
    by_contra! b
    apply nz
    unfold timeCharge actualSignal pulseSignal
    simp only [timeRate,Pi.add_apply]
    rw [indicator_of_notMem b.1,indicator_of_notMem b.2,zero_add,mul_zero]
  exact h.elim (fun q => ⟨q.1,q.2.trans g.2⟩) (fun q => ⟨(neg_nonpos.mpr k.le).trans q.1.le,q.2⟩)

lemma segment_fee (g : Exposure P ch C₀ F) (v : loose a pair)
    (nz : timeCharge P a pair t ≠ 0) :
    ∃ p q price, Point F.N (ceilingR F) (volumeFee F (capD A)) p q
        (t,wave P a pair t) price ∧
      timeCharge P a pair t ≤
        ENNReal.ofReal ((P.eventW (side a pair))⁻¹ * F.N⁻¹) * price := by
  let j : RoughPin := (t,wave P a pair t)
  let c := (1+F.b^2)^8
  let D : ℝ → ℝ := fun _ => capD A
  have h := Support_of_hit nz
  have hj : max t 0 ∈ P.P.J := ⟨le_max_right _ _,max_le h.2 P.P.origin⟩
  have z := segment_window g.pre g.matchA g.trace g.light v.ne hj
  rw [g.back,←g.data] at z
  have y : toll j ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl z.2.2) 8)
  have u : 0 ≤ c := by unfold c; positivity
  have p := (capD_pos A).le
  have g₀ : Fits F.N (ceilingR F) F.T F.a (volumeFee F (capD A))
      (fun i => ENNReal.ofReal c * F.ordinary D i) := by
    apply widen_fits g.supply.big g.supply.big.basic le_rfl (mul_nonneg u (boost_pos g.supply.basic p).le)
    · exact le_add_of_nonneg_right (zero_le_one.trans g.supply.small.paid)
    intro i
    rw [ENNReal.ofReal_mul u,mul_assoc]
    exact mul_le_mul_right (compare_free g.supply.basic p (D:=D) (fun _ _ => ⟨p,le_rfl⟩) _) _
  have g₁ : timeCharge P a pair t ≤
      ENNReal.ofReal ((P.eventW (side a pair))⁻¹ * F.N⁻¹) * (ENNReal.ofReal c * F.ordinary D j) := by
    have h₁ := chord_rate g.pre g.matchA g.trace g.light v.ne h g.back g.data
    have pos := P.event_pos (side a pair)
    have : IsFiniteMeasure (P.eventμ (side a pair)) := P.event_finite _
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr pos.le),ENNReal.ofReal_inv_of_pos pos,
      ←P.event_mass,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),mul_assoc,
      mul_left_comm (ENNReal.ofReal F.N⁻¹),g.size]
    exact mul_le_mul_right (h₁.trans (mul_le_mul_left y _)) _
  have ne : ENNReal.ofReal c * F.ordinary D j ≠ 0 := by
    intro e
    exact nz (nonpos_iff_eq_zero.mp (g₁.trans (by rw [e,mul_zero])))
  obtain ⟨p,q,k⟩ := (g₀ j ne).2
  exact ⟨p,q,_,k,g₁⟩

end
end NewtonI.Spread
