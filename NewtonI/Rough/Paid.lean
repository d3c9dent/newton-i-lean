import NewtonI.Rough.Room

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

set_option maxHeartbeats 4200000 in
theorem paid_terminal {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]

    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)

    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {P K W M₀ : ℝ} (hp : 0 < P) (hk : 0 < K) (hw₀ : 0 ≤ W) (hm₀ : 0 ≤ M₀) 
    {N Λ : ℝ} (room : Room N Λ B (-Tbar) T) (pΛ : P ≤ Λ) (kΛ : K ≤ Λ)
    (wΛ : W ≤ Λ^15) (mΛ : M₀ ≤ Λ) :
    let δ := roughDelta N
    let D := δ^3
    let p := P * δ ^ (150:ℝ)
    let H := N ^ (-(1/4:ℝ))
    ∀ (ν : Measure RoughPin) [IsFiniteMeasure ν], ν univ ≤ ENNReal.ofReal M₀ →
    (∀ g, MeasurePreserving (fun x => act (g,x)) ν ν) →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (base : V → RoughPin) (α : V → PhasePoint)
    (M : SimpleGraph V) (matchM : ∀ {i j k}, M.Adj i j → M.Adj i k → j = k)
    (pulse : V → RoughPin → ℝ → R3)
    (intP : ∀ i y, IntegrableOn (pulse i y) (Icc (-Tbar) T))
    (measP : ∀ i, Measurable (uncurry (pulse i)))
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hadj : M.Adj v w)
    (hs : (base v).1 ∈ Icc (-Tbar) T) (d : ℝ)
    {E : Set RoughPin} (hE : MeasurableSet E)
    (hd : d = H ∨ d = -H)
    (Q : RoughPin → ℝ)
    (hpin : ∀ y ∈ E, y.1 ∈ Icc (-δ) T ∧ y ∉ roughShortHardWindows T δ K ∧
      Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse w y t‖) ≤ K * Q y)
    (hkick : ∀ y ∈ E, y.1 ∈ Icc δ (T-δ) →
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse w y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse w) d y‖)
    (opp : V) (hop : v ∉ (treePath U hU root opp).support)
    (C₀ : ℝ)
    (hbudget : C₀ + 3 * (B.bound * (T - (-Tbar))) + 2*K ≤ W)
    (hspeed : ∀ y ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let X := roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α (update base w y)
      ‖(X v t).2‖ ≤ C₀ ∧ ‖(X opp t).2‖ ≤ W)
    (hEquiv : ∀ r x, act (r,x) ∈ E → ∀ t, pulse w (act (r,x)) t = A r (pulse w x t)),
    let side := fun (y : RoughPin) (t : ℝ) =>
      if d = H then max (y.1+d - (base v).1) (y.1+d - t)
      else max ((base v).1 - (y.1+d)) (t - (y.1+d))
    let gate := side
    let X := fun y => roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α (update base w y)
    let gap := fun y t => ‖(X y w t).1 - (X y opp t).1‖
    let hit := roughJointHit E T D p Prod.fst gap gate
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal δ := by
  have ht := Hf.tbar_pos.le.trans Hf.tbar_le
  have hc := sub_nonneg.mpr (h0.1.trans h0.2)
  have scale := rotate_scale room.toLarge hk hp hw₀ hc
    (Real.exp_pos ((T - (-Tbar)) * (1 + B.lip))).le (zero_le_one : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 14/15) hm₀ kΛ pΛ wΛ room.span
    room.flow room.toLarge.up (by norm_num) mΛ
  intro δ D p H ν _ mass hinv V _ _ U hU _ root base α M matchM pulse intP measP v w hv hw
    hparent hadj hs d E hE hd Q hpin hkick opp hop C₀ hbudget hspeed hEquiv side gate X gap hit
  obtain ⟨hδ,hH,hsmall,hp',htol,cost⟩ := scale
  simp only [one_mul] at htol cost
  have pins (y : RoughPin) (hy : y ∈ E) := by
    obtain ⟨time,away,hq,offset,hard⟩ := hpin y hy
    have tm : y.1 ∈ Icc δ (T-δ) :=
      ⟨le_of_not_ge (fun h => away (Or.inl (Or.inl ⟨time.1,h⟩))),
        le_of_not_ge (fun h => away (Or.inl (Or.inr ⟨h,time.2⟩)))⟩
    have low : δ ≤ Q y := by
      apply le_of_not_ge
      intro h
      apply away
      right
      refine ⟨time,mem_closedBall_zero_iff.mpr ?_⟩
      have pos : 0 ≤ ∫ t in Icc (-Tbar) T, ‖pulse w y t‖ :=
        integral_nonneg (fun _ => norm_nonneg _)
      linarith [norm_nonneg y.2.1,mul_le_mul_of_nonneg_left h hk.le]
    exact And.intro tm (And.intro low (And.intro hq (And.intro offset (And.intro hard (hkick y hy tm)))))
  have mg (t : ℝ) (_ : t ∈ Icc 0 T) : Measurable fun y => gate y t := by
    unfold gate side
    by_cases h : d = H <;> simp only [h,ite_true,ite_false] <;> fun_prop
  have cg (y : RoughPin) : ContinuousOn (gate y) (Icc 0 T) := by
    apply Continuous.continuousOn
    unfold gate side
    by_cases h : d = H <;> simp only [h,ite_true,ite_false] <;> fun_prop
  have bound := rough_actual_kick_terminal rot ν A act hact hRot hOrbit hinv hmul hiso hzero htrans
    Hf h0 U hU root base α M matchM pulse intP measP hv hw hparent hadj hs d
    (div_pos hδ hk) hp' hH.le hk.le hw₀ hE δ hδ hsmall hd Q pins le_rfl opp hop C₀ hbudget
    hspeed ht gate mg cg hEquiv (by
      intro y _ t _ _ hg
      have hs' : side y t ≤ 0 := hg
      unfold side at hs'
      split at hs'
      · rename_i he
        exact Or.inl ⟨he,sub_nonpos.mp (max_le_iff.mp hs').1,sub_nonpos.mp (max_le_iff.mp hs').2⟩
      · rename_i he
        exact Or.inr ⟨hd.resolve_left he,sub_nonpos.mp (max_le_iff.mp hs').1,sub_nonpos.mp (max_le_iff.mp hs').2⟩)
    htol
  exact ⟨bound.1,bound.2.trans ((mul_le_mul' le_rfl mass).trans cost)⟩

set_option maxHeartbeats 4200000 in
theorem paid_successor {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]

    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)

    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {P K W M₀ : ℝ} (hp : 0 < P) (hk : 0 < K) (hw₀ : 0 ≤ W) (hm₀ : 0 ≤ M₀) 
    {N Λ : ℝ} (room : Room N Λ B (-Tbar) T) (pΛ : P ≤ Λ) (kΛ : K ≤ Λ)
    (wΛ : W ≤ Λ^15) (mΛ : M₀ ≤ Λ) :
    let δ := roughDelta N
    let D := δ^3
    let p := P * δ ^ (150:ℝ)
    let H := N ^ (-(1/4:ℝ))
    ∀ (ν : Measure RoughPin) [IsFiniteMeasure ν], ν univ ≤ ENNReal.ofReal M₀ →
    (∀ g, MeasurePreserving (fun x => act (g,x)) ν ν) →
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (base : V → RoughPin) (α : V → PhasePoint)
    (M : SimpleGraph V) (matchM : ∀ {i j k}, M.Adj i j → M.Adj i k → j = k)
    (pulse : V → RoughPin → ℝ → R3)
    (intP : ∀ i y, IntegrableOn (pulse i y) (Icc (-Tbar) T))
    (measP : ∀ i, Measurable (uncurry (pulse i)))
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hadj : M.Adj v w)
    {z : V} (hz : 0 < U.dist root z) (hnext : treeParent U hU root z hz = w)
    (m : Icc (-Tbar) T) (hm : (m : ℝ) = (base z).1)
    (hs : (base v).1 ∈ Icc (-Tbar) T) (d : ℝ)
    {E : Set RoughPin} (hE : MeasurableSet E)
    (hd : d = H ∨ d = -H)
    (Q : RoughPin → ℝ)
    (hpin : ∀ y ∈ E, y.1 ∈ Icc (-δ) T ∧ y ∉ roughShortHardWindows T δ K ∧
      Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse w y t‖) ≤ K * Q y)
    (hkick : ∀ y ∈ E, y.1 ∈ Icc δ (T-δ) →
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse w y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse w) d y‖)
    (opp : V) (hop : v ∉ (treePath U hU root opp).support)
    (C₀ : ℝ)
    (hbudget : C₀ + 3 * (B.bound * (T - (-Tbar))) + 2*K +
      ‖(base z).2.2‖ + (∫ t in Icc (-Tbar) T,
        ‖(roughIncident U hU root M (a := -Tbar) (b := T) pulse intP base).force z t‖) ≤ W)
    (hspeed : ∀ y ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let X := roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α (update base w y)
      ‖(X v t).2‖ ≤ C₀ ∧ ‖(X opp t).2‖ ≤ W)
    (hEquiv : ∀ r x, act (r,x) ∈ E → ∀ t, pulse w (act (r,x)) t = A r (pulse w x t)),
    let side := fun (y : RoughPin) (t : ℝ) =>
      if d = H then max (y.1+d - (base v).1) (y.1+d - (m : ℝ))
      else max ((base v).1 - (y.1+d)) ((m : ℝ) - (y.1+d))
    let gate := fun (y : RoughPin) (t : ℝ) => max (side y t) (max
      (|t-m| - |(m : ℝ)-y.1|/2)
      ((Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| - |(m : ℝ)-y.1|/4))
    let X := fun y => roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α (update base w y)
    let gap := fun y t => ‖(X y z t).1 - (X y opp t).1‖
    let hit := roughJointHit E T D p Prod.fst gap gate
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal δ := by
  have ht := Hf.tbar_pos.le.trans Hf.tbar_le
  have hc := sub_nonneg.mpr (h0.1.trans h0.2)
  have scale := rotate_scale room.toLarge hk hp hw₀ hc
    (Real.exp_pos ((T - (-Tbar)) * (1 + B.lip))).le (Real.exp_pos (max 1 B.lip * (T - (-Tbar)))).le
    (by norm_num : (0:ℝ) < 1/3) hm₀ kΛ pΛ wΛ room.span
    room.flow room.step (by norm_num) mΛ
  intro δ D p H ν _ mass hinv V _ _ U hU _ root base α M matchM pulse intP measP v w hv hw
    hparent hadj z hz hnext m hm hs d E hE hd Q hpin hkick opp hop C₀ hbudget hspeed hEquiv side gate X gap hit
  obtain ⟨hδ,hH,hsmall,hp',htol,cost⟩ := scale
  have pins (y : RoughPin) (hy : y ∈ E) := by
    obtain ⟨time,away,hq,offset,hard⟩ := hpin y hy
    have tm : y.1 ∈ Icc δ (T-δ) :=
      ⟨le_of_not_ge (fun h => away (Or.inl (Or.inl ⟨time.1,h⟩))),
        le_of_not_ge (fun h => away (Or.inl (Or.inr ⟨h,time.2⟩)))⟩
    have low : δ ≤ Q y := by
      apply le_of_not_ge
      intro h
      apply away
      right
      refine ⟨time,mem_closedBall_zero_iff.mpr ?_⟩
      have pos : 0 ≤ ∫ t in Icc (-Tbar) T, ‖pulse w y t‖ :=
        integral_nonneg (fun _ => norm_nonneg _)
      linarith [norm_nonneg y.2.1,mul_le_mul_of_nonneg_left h hk.le]
    exact And.intro tm (And.intro low (And.intro hq (And.intro offset (And.intro hard (hkick y hy tm)))))
  have mg (t : ℝ) (_ : t ∈ Icc 0 T) : Measurable fun y => gate y t := by
    unfold gate side
    apply Continuous.measurable
    apply Continuous.max
    · by_cases h : d = H <;> simp only [h,ite_true,ite_false] <;> fun_prop
    · exact (continuous_const.sub (((continuous_const.sub continuous_fst).abs).div_const _)).max
        (continuous_const.sub (((continuous_const.sub continuous_fst).abs).div_const _))
  have cg (y : RoughPin) : ContinuousOn (gate y) (Icc 0 T) := by
    apply Continuous.continuousOn
    unfold gate side
    apply Continuous.max
    · exact continuous_const
    · exact ((continuous_id.sub continuous_const).abs.sub continuous_const).max
        ((continuous_const.mul (continuous_id.sub continuous_const).abs).sub continuous_const)
  have bound := rough_actual_kick_successor rot ν A act hact hRot hOrbit hinv hmul hiso hzero htrans
    Hf h0 U hU root base α M matchM pulse intP measP hv hw hparent hadj hz hnext m hm hs d
    (div_pos hδ hk) hp' hH.le hk.le hw₀ hE δ hδ hsmall hd Q pins le_rfl opp hop C₀ hbudget
    hspeed ht gate mg cg hEquiv (by
      intro y _ t _ _ hg
      obtain ⟨hs',hg'⟩ := max_le_iff.mp hg
      refine ⟨Or.inr ⟨sub_nonpos.mp (max_le_iff.mp hg').1,sub_nonpos.mp (max_le_iff.mp hg').2⟩,?_⟩
      unfold side at hs'
      split at hs'
      · rename_i he
        exact Or.inl ⟨he,sub_nonpos.mp (max_le_iff.mp hs').1,sub_nonpos.mp (max_le_iff.mp hs').2⟩
      · rename_i he
        exact Or.inr ⟨hd.resolve_left he,sub_nonpos.mp (max_le_iff.mp hs').1,sub_nonpos.mp (max_le_iff.mp hs').2⟩)
    htol
  exact ⟨bound.1,bound.2.trans ((mul_le_mul' le_rfl mass).trans cost)⟩
end
end NewtonI.Rough
