import NewtonI.Rough.Paid

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

set_option maxHeartbeats 2700000 in
theorem interior_terminal {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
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
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (α : V → PhasePoint)
    (M : SimpleGraph V) (matchM : ∀ {i j k}, M.Adj i j → M.Adj i k → j = k)
    (pulse : V → RoughPin → ℝ → R3)
    (intP : ∀ i y, IntegrableOn (pulse i y) (Icc (-Tbar) T))
    (measP : ∀ i, Measurable (uncurry (pulse i)))
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hadj : M.Adj v w)
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (mass : ν w univ ≤ ENNReal.ofReal M₀)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) (roughInteriorLaw δ T (ν w)) (roughInteriorLaw δ T (ν w)))
    (free : V → Prop) [DecidablePred free] (fw : free w)
    (fixed : {i // ¬free i} → RoughPin)
    (opp : V) (hop : v ∉ (treePath U hU root opp).support)
    (d : ℝ) (hd : d = H ∨ d = -H) (Q : RoughPin → ℝ) (C₀ : ℝ)
    (hbudget : C₀ + 3 * (B.bound * (T - (-Tbar))) + 2*K ≤ W)
    (E : Set (V → RoughPin)) (hE : MeasurableSet E),
    let X := roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α
    (∀ u ∈ E, (u v).1 ∈ Icc (-Tbar) T) →
    (∀ u ∈ E, let y := u w
      y.1 ∈ Icc (-δ) T ∧ y ∉ roughShortHardWindows T δ K ∧
      Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse w y t‖) ≤ K * Q y) →
    (∀ u ∈ E, let y := u w
      y.1 ∈ Icc δ (T-δ) →
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse w y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse w) d y‖) →
    (∀ u ∈ E, ∀ t ∈ Icc (-Tbar) T, ‖(X u v t).2‖ ≤ C₀ ∧ ‖(X u opp t).2‖ ≤ W) →
    (∀ r x u, update u w (act (r,x)) ∈ E → ∀ t, pulse w (act (r,x)) t = A r (pulse w x t)) →
    (∀ u ∈ E, ∃ t ∈ Icc 0 T, D ≤ |t-(u w).1| ∧
      ‖(X u w t).1 - (X u opp t).1‖ ≤ p ∧
      (if d = H then (u w).1+d ≤ (u v).1 ∧ (u w).1+d ≤ t
       else (u v).1 ≤ (u w).1+d ∧ t ≤ (u w).1+d)) →
    Measure.pi (fun i : Subtype free => ν i) (roughPinSection free fixed E) ≤
      ENNReal.ofReal δ * ∏ i ∈ Finset.univ.erase (⟨w,fw⟩ : Subtype free), ν i.val univ := by
  have pay := paid_terminal rot A act hact hRot hOrbit hmul hiso hzero htrans
    Hf h0 hp hk hw₀ hm₀ room pΛ kΛ wΛ mΛ
  intro δ D p H V _ _ U hU _ root α M matchM pulse intP measP v w hv hw hparent hadj
    ν _ mass hinv free _ fw fixed opp hop d hd Q C₀ hbudget E hE X htime hpin hkick hspeed heq hhit
  refine rough_path_charge ν free fixed ⟨w,fw⟩ hE ?_
  intro base
  let S := (update base w) ⁻¹' E
  have meas : MeasurableSet S := (show Measurable (update base w) by fun_prop) hE
  change ν w S ≤ _
  by_cases h : S.Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le
  obtain ⟨y,hy⟩ := h
  have ht := htime (update base w y) hy
  have hvw := hadj.ne
  rw [update_of_ne hvw] at ht
  have hs := ht
  have sub : S ⊆ {x : RoughPin | x.1 ∈ Icc δ (T-δ)} := by
    intro x hx
    have hh := hpin (update base w x) hx
    simp only [update_self] at hh
    exact ⟨le_of_not_ge (fun h => hh.2.1 (Or.inl (Or.inl ⟨hh.1.1,h⟩))),
      le_of_not_ge (fun h => hh.2.1 (Or.inl (Or.inr ⟨h,hh.1.2⟩)))⟩
  have eq : roughInteriorLaw δ T (ν w) S = ν w S := by
    unfold roughInteriorLaw
    rw [Measure.restrict_apply meas,inter_eq_self_of_subset_left sub]
  rw [← eq]
  letI : IsFiniteMeasure (roughInteriorLaw δ T (ν w)) := by unfold roughInteriorLaw; infer_instance
  have mass' : roughInteriorLaw δ T (ν w) univ ≤ ENNReal.ofReal M₀ :=
    (Measure.restrict_le_self univ).trans mass
  have paid := pay (roughInteriorLaw δ T (ν w)) mass' hinv U hU root base α M matchM pulse intP measP hv hw hparent
    hadj hs d meas hd Q (by
      intro x hx
      have hh := hpin (update base w x) hx
      simpa only [update_self] using hh) (by
      intro x hx
      have hh := hkick (update base w x) hx
      simpa only [update_self] using hh) opp hop C₀ hbudget
      (fun x hx => hspeed _ hx) (fun r x => heq r x base)
  refine (measure_mono ?_).trans paid.2
  intro x hx
  obtain ⟨t,htt,hfar,hgap,hside⟩ := hhit (update base w x) hx
  rw [update_self] at hfar
  simp only [update_self,update_of_ne hvw] at hside
  refine ⟨hx,t,htt,hfar,?_,hgap⟩
  unfold H at hside
  by_cases hh : d = N ^ (-(1/4:ℝ)) <;> simp only [hh,ite_true,ite_false] at hside ⊢ <;>
    exact max_le (sub_nonpos.mpr hside.1) (sub_nonpos.mpr hside.2)

set_option maxHeartbeats 2700000 in
theorem interior_successor {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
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
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (α : V → PhasePoint)
    (M : SimpleGraph V) (matchM : ∀ {i j k}, M.Adj i j → M.Adj i k → j = k)
    (pulse : V → RoughPin → ℝ → R3)
    (intP : ∀ i y, IntegrableOn (pulse i y) (Icc (-Tbar) T))
    (measP : ∀ i, Measurable (uncurry (pulse i)))
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hadj : M.Adj v w)
    {z : V} (hz : 0 < U.dist root z) (hnext : treeParent U hU root z hz = w)
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (mass : ν w univ ≤ ENNReal.ofReal M₀)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) (roughInteriorLaw δ T (ν w)) (roughInteriorLaw δ T (ν w)))
    (free : V → Prop) [DecidablePred free] (fw : free w)
    (fixed : {i // ¬free i} → RoughPin)
    (opp : V) (hop : v ∉ (treePath U hU root opp).support)
    (d : ℝ) (hd : d = H ∨ d = -H) (Q : RoughPin → ℝ) (C₀ : ℝ)
    (R : ℝ)
    (hbudget : C₀ + 3 * (B.bound * (T - (-Tbar))) + 2*K + R + K ≤ W)
    (E : Set (V → RoughPin)) (hE : MeasurableSet E),
    let X := roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α
    (∀ u ∈ E, (u v).1 ∈ Icc (-Tbar) T ∧ (u z).1 ∈ Icc (-Tbar) T ∧
      ‖(u z).2.2‖ ≤ R ∧
      ∀ i, roughChild U hU root M z i →
        (∫ t in Icc (-Tbar) T, ‖pulse i (u i) t‖) ≤ K) →
    (∀ u ∈ E, let y := u w
      y.1 ∈ Icc (-δ) T ∧ y ∉ roughShortHardWindows T δ K ∧
      Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse w y t‖) ≤ K * Q y) →
    (∀ u ∈ E, let y := u w
      y.1 ∈ Icc δ (T-δ) →
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse w y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse w) d y‖) →
    (∀ u ∈ E, ∀ t ∈ Icc (-Tbar) T, ‖(X u v t).2‖ ≤ C₀ ∧ ‖(X u opp t).2‖ ≤ W) →
    (∀ r x u, update u w (act (r,x)) ∈ E → ∀ t, pulse w (act (r,x)) t = A r (pulse w x t)) →
    (∀ u ∈ E, ∃ t ∈ Icc 0 T, D ≤ |t-(u w).1| ∧
      ‖(X u z t).1 - (X u opp t).1‖ ≤ p ∧
      |t-(u z).1| ≤ |(u z).1-(u w).1|/2 ∧
      (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-(u z).1| ≤ |(u z).1-(u w).1|/4 ∧
      (if d = H then (u w).1+d ≤ (u v).1 ∧ (u w).1+d ≤ (u z).1
       else (u v).1 ≤ (u w).1+d ∧ (u z).1 ≤ (u w).1+d)) →
    Measure.pi (fun i : Subtype free => ν i) (roughPinSection free fixed E) ≤
      ENNReal.ofReal δ * ∏ i ∈ Finset.univ.erase (⟨w,fw⟩ : Subtype free), ν i.val univ := by
  have pay := paid_successor rot A act hact hRot hOrbit hmul hiso hzero htrans
    Hf h0 hp hk hw₀ hm₀ room pΛ kΛ wΛ mΛ
  intro δ D p H V _ _ U hU _ root α M matchM pulse intP measP v w hv hw hparent hadj
    z hz hnext ν _ mass hinv free _ fw fixed opp hop d hd Q C₀ R hbudget E hE X htime hpin hkick hspeed heq hhit
  refine rough_path_charge ν free fixed ⟨w,fw⟩ hE ?_
  intro base
  let S := (update base w) ⁻¹' E
  have meas : MeasurableSet S := (show Measurable (update base w) by fun_prop) hE
  change ν w S ≤ _
  by_cases h : S.Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le
  obtain ⟨y,hy⟩ := h
  have ht := htime (update base w y) hy
  have hvw := hadj.ne
  have hzw : z ≠ w := by
    have hh := (treeParent_spec U hU root z hz).2
    rw [hnext] at hh
    rintro rfl
    omega
  rw [update_of_ne hvw,update_of_ne hzw] at ht
  obtain ⟨hs,hm,hr,hmass⟩ := ht
  let m : Icc (-Tbar) T := ⟨(base z).1,hm⟩
  have bound : (∫ t in Icc (-Tbar) T,
      ‖(roughIncident U hU root M (a := -Tbar) (b := T) pulse intP base).force z t‖) ≤ K := by
    have hn : ¬ ∃ i, roughChild U hU root M i z := by
      rintro ⟨i,hz',rfl,ha⟩
      rw [hnext] at ha
      have h := matchM ha hadj.symm
      have h₁ := (treeParent_spec U hU root w hw).2
      have h₂ := (treeParent_spec U hU root z hz).2
      rw [hparent] at h₁
      rw [hnext,h] at h₂
      omega
    classical
    by_cases ho : ∃ i, roughChild U hU root M z i
    · have hi := hmass _ ho.choose_spec
      have ne : ho.choose ≠ w := by
        have hh := ho.choose_spec
        generalize ho.choose = i at hh ⊢
        rintro rfl
        obtain ⟨hw',par,_⟩ := hh
        have h₁ := (treeParent_spec U hU root i hw').2
        have h₂ := (treeParent_spec U hU root z hz).2
        rw [par] at h₁
        rw [hnext] at h₂
        omega
      rw [update_of_ne ne] at hi
      simpa only [roughIncident,dif_pos ho,Pi.neg_apply,norm_neg] using hi
    simp only [roughIncident,dif_neg ho,if_neg hn,Pi.zero_apply,norm_zero,integral_zero]
    exact hk.le
  have sub : S ⊆ {x : RoughPin | x.1 ∈ Icc δ (T-δ)} := by
    intro x hx
    have hh := hpin (update base w x) hx
    simp only [update_self] at hh
    exact ⟨le_of_not_ge (fun h => hh.2.1 (Or.inl (Or.inl ⟨hh.1.1,h⟩))),
      le_of_not_ge (fun h => hh.2.1 (Or.inl (Or.inr ⟨h,hh.1.2⟩)))⟩
  have eq : roughInteriorLaw δ T (ν w) S = ν w S := by
    unfold roughInteriorLaw
    rw [Measure.restrict_apply meas,inter_eq_self_of_subset_left sub]
  rw [← eq]
  letI : IsFiniteMeasure (roughInteriorLaw δ T (ν w)) := by unfold roughInteriorLaw; infer_instance
  have mass' : roughInteriorLaw δ T (ν w) univ ≤ ENNReal.ofReal M₀ :=
    (Measure.restrict_le_self univ).trans mass
  have paid := pay (roughInteriorLaw δ T (ν w)) mass' hinv U hU root base α M matchM pulse intP measP hv hw hparent
    hadj hz hnext m rfl hs d meas hd Q (by
      intro x hx
      have hh := hpin (update base w x) hx
      simpa only [update_self] using hh) (by
      intro x hx
      have hh := hkick (update base w x) hx
      simpa only [update_self] using hh) opp hop C₀ (by linarith)
      (fun x hx => hspeed _ hx) (fun r x => heq r x base)
  refine (measure_mono ?_).trans paid.2
  intro x hx
  obtain ⟨t,htt,hfar,hgap,h1,h2,hside⟩ := hhit (update base w x) hx
  rw [update_self] at hfar
  simp only [update_self,update_of_ne hvw,update_of_ne hzw] at hside
  refine ⟨hx,t,htt,hfar,?_,hgap⟩
  rw [update_self,update_of_ne hzw] at h1 h2
  refine max_le ?_ (max_le (sub_nonpos.mpr h1) (sub_nonpos.mpr h2))
  unfold H at hside
  by_cases hh : d = N ^ (-(1/4:ℝ)) <;> simp only [hh,ite_true,ite_false] at hside ⊢ <;>
    exact max_le (sub_nonpos.mpr hside.1) (sub_nonpos.mpr hside.2)
end
end NewtonI.Rough
