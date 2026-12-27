import CoulombR3.Section2.RoughMixed

open Set SimpleGraph MeasureTheory Function
open scoped ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1

set_option maxHeartbeats 2300000 in
theorem rough_actual_kick_terminal {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) ν ν)
    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (base : V → RoughPin) (α : V → PhasePoint)
    (M : SimpleGraph V) (matchM : ∀ {i j k}, M.Adj i j → M.Adj i k → j = k)
    (pulse : V → RoughPin → ℝ → R3)
    (intP : ∀ i y, IntegrableOn (pulse i y) (Icc (-Tbar) T))
    (measP : ∀ i, Measurable (uncurry (pulse i)))
    {v w : V} (hv : 0 < U.dist root v) (hw : 0 < U.dist root w)
    (hparent : treeParent U hU root w hw = v)
    (hadj : M.Adj v w)
    (hs : (base v).1 ∈ Icc (-Tbar) T) (d : ℝ)
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : H ≤ δ) (hd : d = H ∨ d = -H)
    (Q : RoughPin → ℝ)
    (hpin : ∀ y ∈ E, y.1 ∈ Icc δ (T-δ) ∧ δ ≤ Q y ∧ Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse w y t‖) ≤ K * Q y ∧
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse w y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse w) d y‖)
    (hscale : R₀ ≤ δ / K)
    (opp : V) (hop : v ∉ (treePath U hU root opp).support)
    (C₀ : ℝ)
    (hbudget : C₀ + 3 * (B.bound * (T - (-Tbar))) + 2*K ≤ W)
    (hspeed : ∀ y ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let X := roughOrbit U hU root B (roughIncident U hU root M pulse intP) h0 α (update base w y)
      ‖(X v t).2‖ ≤ C₀ ∧ ‖(X opp t).2‖ ≤ W)
    (hT : 0 ≤ T) (gate : RoughPin → ℝ → ℝ)
    (hmGate : ∀ t ∈ Icc 0 T, Measurable fun y => gate y t)
    (hcGate : ∀ y, ContinuousOn (gate y) (Icc 0 T))
    (hEquiv : ∀ r x, act (r,x) ∈ E → ∀ t, pulse w (act (r,x)) t = A r (pulse w x t))
    (hside : ∀ y ∈ E, ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 →
      ((d = H ∧ y.1+d ≤ (base v).1 ∧ y.1+d ≤ t) ∨
        (d = -H ∧ (base v).1 ≤ y.1+d ∧ t ≤ y.1+d))) :
    let X := fun y => roughOrbit U hU root B (roughIncident U hU root M pulse intP) h0 α (update base w y)
    let gap := fun y t => ‖(X y w t).1 - (X y opp t).1‖
    let hit := roughJointHit E T D p Prod.fst gap gate
    let C := T - (-Tbar)
    let L := Real.exp (C * (1 + B.lip))
    let η := p + (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    η ≤ D →
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(14/15))^2 * (η/D)) * ν univ := by
  intro X gap hit C L tol htol
  by_cases hem : E.Nonempty
  case neg =>
    have he : hit = ∅ := eq_empty_of_forall_notMem fun y hy => hem ⟨y,hy.1⟩
    rw [he,measure_empty]
    exact ⟨MeasurableSet.empty,bot_le⟩
  obtain ⟨y₀,hy₀⟩ := hem
  let G₀ := roughIncident U hU root M pulse intP
  let g := fun y => G₀ (update base w y)
  let g₀ := G₀ base
  let a := treeParent U hU root v hv
  let s := fun _ : RoughPin => (⟨(base v).1,hs⟩ : Icc (-Tbar) T)
  let τ := fun y : RoughPin => projIcc (-Tbar) T (h0.1.trans h0.2) y.1
  let q := fun _ : RoughPin => roughOrbit U hU root B G₀ h0 α base a (base v).1 + (base v).2
  obtain ⟨_,hg,hloc⟩ := roughIncident_inputs U hU root M pulse intP measP
  have other (u : V) (hu : u ≠ v) (hu' : u ≠ w) (y : RoughPin) :
      (g y).force u = g₀.force u := by
    apply hloc _ _ u (update_of_ne hu' _ _)
    intro j hj hj'
    exact update_of_ne (by rintro rfl; exact hu (hj'.symm.trans hparent)) _ _
  have hbase (u : V) : Measurable (g₀.force u) :=
    (hg u).comp (f := fun t : ℝ => (base,t)) (measurable_const.prodMk measurable_id)
  have signs (y : RoughPin) : (g y).force v = -pulse w y ∧ (g y).force w = pulse w y := by
    have h := roughIncident_signs U hU root M pulse intP matchM (update base w y)
      (show roughChild U hU root M v w from ⟨hw,hparent,hadj⟩)
    rw [update_self] at h
    exact h
  have avoid (u : V) (hu : v ∉ (treePath U hU root u).support) :
      w ∉ (treePath U hU root u).support := by
    intro hw'
    have hsub := rough_parent_path_subset U hU hw
    have hp := hsub (treePath U hU root (treeParent U hU root w hw)).end_mem_support
    rw [hparent] at hp
    apply hu
    apply (treePath U hU root u).support_takeUntil_subset_support hw'
    rw [eq_treePath_of_isPath U hU ((treePath_isPath U hU root u).takeUntil hw')]
    exact hp
  have ha := rough_child_not_ancestor_of_parent U hU root v hv
  have off (u : V) (hu : v ∉ (treePath U hU root u).support) (y : RoughPin)
      (i : V) (hi : i ∈ (treePath U hU root u).support) : (g y).force i = g₀.force i :=
    other i (by rintro rfl; contradiction) (by rintro rfl; exact avoid _ hu hi) y
  have fixed (u : V) (hu : v ∉ (treePath U hU root u).support) (y : RoughPin) (t : ℝ) :
      X y u t = roughOrbit U hU root B G₀ h0 α base u t :=
    rough_hard_change_off_ancestors U hU root B h0 (g y) g₀ _ _ α u t
      (fun i hi => update_of_ne (by rintro rfl; exact avoid _ hu hi) _ _) (off u hu y)
  have hspeed₀ := hspeed y₀ hy₀
  have hvw := hadj.ne
  have hentry : X y₀ v (base v).1 = q y₀ := by
    let p₀ := update base w y₀
    have pe : p₀ v = base v := update_of_ne hvw _ _
    have hh := roughArrayForest_child_at_raw U hU root (g y₀) B h0 p₀ α hv hs hs
      (base v).2.1 (base v).2.2 pe
    dsimp only at hh
    rw [(B.flow hs ((g y₀).integrable v)).initial hs] at hh
    exact hh.trans (congrArg (fun r : PhasePoint => r + (base v).2) (fixed a ha y₀ _))
  have hqv : ‖(q y₀).2‖ ≤ C₀ := hentry ▸ (hspeed₀ _ hs).1
  have htime (r x) (he : act (r,x) ∈ E) : (act (r,x)).1 = (τ x : ℝ) := by
    have ht := (hpin _ he).1
    rw [hRot] at ht ⊢
    change δ ≤ x.1 ∧ x.1 ≤ T-δ at ht
    have hm : x.1 ∈ Icc (-Tbar) T := ⟨by linarith [h0.1],by linarith⟩
    unfold τ
    rw [projIcc_of_mem (h0.1.trans h0.2) hm]
  have b := rough_kick_terminal rot ν A act hact hRot hOrbit hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent (avoid a ha) s τ (fun _ => 0) q (pulse w) (intP w)
    (fun _ => rfl) (fun _ => rfl) d (measP w) other hbase hR₀ hp hH hK hW hE δ hδ hsmall hd Q
    hpin hscale (fun x => by change ‖(q y₀).2‖ + 3 * (B.bound * (T - (-Tbar))) + 2*K ≤ W
                             ; unfold g₀ G₀ at *; linarith) opp
    (fun t ht => by
      have h : ‖(X y₀ opp t).2‖ ≤ W := (hspeed₀ _ ht).2
      rw [fixed _ hop] at h
      exact h)
    (fun y => (signs y).1) (fun y => (signs y).2) (fun y _ => off a ha y)
    htime hT gate hmGate hcGate hEquiv hside htol
  have eq : gap = fun y t => ‖(X y w t).1 -
      (roughOrbit U hU root B G₀ h0 α base opp t).1‖ := by
    funext y t
    unfold gap
    rw [fixed _ hop]
  unfold hit
  rw [eq]
  exact b

set_option maxHeartbeats 2300000 in
theorem rough_actual_kick_successor {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]
    (ν : Measure RoughPin) [IsFiniteMeasure ν]
    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)
    (hinv : ∀ g, MeasurePreserving (fun x => act (g,x)) ν ν)
    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {V : Type*} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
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
    {R₀ D p W H K : ℝ} (hR₀ : 0 < R₀) (hp : 0 < p) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hW : 0 ≤ W)
    {E : Set RoughPin} (hE : MeasurableSet E)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : H ≤ δ) (hd : d = H ∨ d = -H)
    (Q : RoughPin → ℝ)
    (hpin : ∀ y ∈ E, y.1 ∈ Icc δ (T-δ) ∧ δ ≤ Q y ∧ Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse w y t‖) ≤ K * Q y ∧
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse w y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse w) d y‖)
    (hscale : R₀ ≤ δ / K)
    (opp : V) (hop : v ∉ (treePath U hU root opp).support)
    (C₀ : ℝ)
    (hbudget : C₀ + 3 * (B.bound * (T - (-Tbar))) + 2*K +
      ‖(base z).2.2‖ + (∫ t in Icc (-Tbar) T,
        ‖(roughIncident U hU root M pulse intP base).force z t‖) ≤ W)
    (hspeed : ∀ y ∈ E, ∀ t ∈ Icc (-Tbar) T,
      let X := roughOrbit U hU root B (roughIncident U hU root M pulse intP) h0 α (update base w y)
      ‖(X v t).2‖ ≤ C₀ ∧ ‖(X opp t).2‖ ≤ W)
    (hT : 0 ≤ T) (gate : RoughPin → ℝ → ℝ)
    (hmGate : ∀ t ∈ Icc 0 T, Measurable fun y => gate y t)
    (hcGate : ∀ y, ContinuousOn (gate y) (Icc 0 T))
    (hEquiv : ∀ r x, act (r,x) ∈ E → ∀ t, pulse w (act (r,x)) t = A r (pulse w x t))
    (hside : ∀ y ∈ E, ∀ t ∈ Icc 0 T, D ≤ |t-y.1| → gate y t ≤ 0 →
      ((m : ℝ) ∈ uIcc y.1 t ∨ (|t-m| ≤ |(m : ℝ)-y.1| / 2 ∧
        (Real.exp (max 1 B.lip * (T - (-Tbar))))^2 * |t-m| ≤ |(m : ℝ)-y.1| / 4)) ∧
      ((d = H ∧ y.1+d ≤ (base v).1 ∧ y.1+d ≤ (m : ℝ)) ∨
        (d = -H ∧ (base v).1 ≤ y.1+d ∧ (m : ℝ) ≤ y.1+d))) :
    let X := fun y => roughOrbit U hU root B (roughIncident U hU root M pulse intP) h0 α (update base w y)
    let gap := fun y t => ‖(X y z t).1 - (X y opp t).1‖
    let hit := roughJointHit E T D p Prod.fst gap gate
    let C := T - (-Tbar)
    let L := Real.exp (C * (1 + B.lip))
    let η := p + Real.exp (max 1 B.lip * C) * (((K*H + K*H*(C+2))*L + p + K*H*(C+2))*L + K*H)
    η ≤ D →
    MeasurableSet hit ∧ ν hit ≤ ENNReal.ofReal (8 * (1024 / R₀^2) * ((2+2*W)/(1/3))^2 * (η/D)) * ν univ := by
  intro X gap hit C L tol htol
  by_cases hem : E.Nonempty
  case neg =>
    have he : hit = ∅ := eq_empty_of_forall_notMem fun y hy => hem ⟨y,hy.1⟩
    rw [he,measure_empty]
    exact ⟨MeasurableSet.empty,bot_le⟩
  obtain ⟨y₀,hy₀⟩ := hem
  let G₀ := roughIncident U hU root M pulse intP
  let g := fun y => G₀ (update base w y)
  let g₀ := G₀ base
  let a := treeParent U hU root v hv
  let s := fun _ : RoughPin => (⟨(base v).1,hs⟩ : Icc (-Tbar) T)
  let τ := fun y : RoughPin => projIcc (-Tbar) T (h0.1.trans h0.2) y.1
  let q := fun _ : RoughPin => roughOrbit U hU root B G₀ h0 α base a (base v).1 + (base v).2
  obtain ⟨_,hg,hloc⟩ := roughIncident_inputs U hU root M pulse intP measP
  have other (u : V) (hu : u ≠ v) (hu' : u ≠ w) (y : RoughPin) :
      (g y).force u = g₀.force u := by
    apply hloc _ _ u (update_of_ne hu' _ _)
    intro j hj hj'
    exact update_of_ne (by rintro rfl; exact hu (hj'.symm.trans hparent)) _ _
  have hbase (u : V) : Measurable (g₀.force u) :=
    (hg u).comp (f := fun t : ℝ => (base,t)) (measurable_const.prodMk measurable_id)
  have signs (y : RoughPin) : (g y).force v = -pulse w y ∧ (g y).force w = pulse w y := by
    have h := roughIncident_signs U hU root M pulse intP matchM (update base w y)
      (show roughChild U hU root M v w from ⟨hw,hparent,hadj⟩)
    rw [update_self] at h
    exact h
  have avoid (u : V) (hu : v ∉ (treePath U hU root u).support) :
      w ∉ (treePath U hU root u).support := by
    intro hw'
    have hsub := rough_parent_path_subset U hU hw
    have hp := hsub (treePath U hU root (treeParent U hU root w hw)).end_mem_support
    rw [hparent] at hp
    apply hu
    apply (treePath U hU root u).support_takeUntil_subset_support hw'
    rw [eq_treePath_of_isPath U hU ((treePath_isPath U hU root u).takeUntil hw')]
    exact hp
  have ha := rough_child_not_ancestor_of_parent U hU root v hv
  have off (u : V) (hu : v ∉ (treePath U hU root u).support) (y : RoughPin)
      (i : V) (hi : i ∈ (treePath U hU root u).support) : (g y).force i = g₀.force i :=
    other i (by rintro rfl; contradiction) (by rintro rfl; exact avoid _ hu hi) y
  have fixed (u : V) (hu : v ∉ (treePath U hU root u).support) (y : RoughPin) (t : ℝ) :
      X y u t = roughOrbit U hU root B G₀ h0 α base u t :=
    rough_hard_change_off_ancestors U hU root B h0 (g y) g₀ _ _ α u t
      (fun i hi => update_of_ne (by rintro rfl; exact avoid _ hu hi) _ _) (off u hu y)
  have hspeed₀ := hspeed y₀ hy₀
  have hvw := hadj.ne
  have hentry : X y₀ v (base v).1 = q y₀ := by
    let p₀ := update base w y₀
    have pe : p₀ v = base v := update_of_ne hvw _ _
    have hh := roughArrayForest_child_at_raw U hU root (g y₀) B h0 p₀ α hv hs hs
      (base v).2.1 (base v).2.2 pe
    dsimp only at hh
    rw [(B.flow hs ((g y₀).integrable v)).initial hs] at hh
    exact hh.trans (congrArg (fun r : PhasePoint => r + (base v).2) (fixed a ha y₀ _))
  have hqv : ‖(q y₀).2‖ ≤ C₀ := hentry ▸ (hspeed₀ _ hs).1
  have htime (r x) (he : act (r,x) ∈ E) : (act (r,x)).1 = (τ x : ℝ) := by
    have ht := (hpin _ he).1
    rw [hRot] at ht ⊢
    change δ ≤ x.1 ∧ x.1 ≤ T-δ at ht
    have hm : x.1 ∈ Icc (-Tbar) T := ⟨by linarith [h0.1],by linarith⟩
    unfold τ
    rw [projIcc_of_mem (h0.1.trans h0.2) hm]
  have b := rough_kick_successor rot ν A act hact hRot hOrbit hinv hmul hiso hzero htrans Hf h0
    U hU root base α g g₀ hv hw hparent (avoid a ha) hz hnext m hm s τ (fun _ => 0) q (pulse w) (intP w)
    (fun _ => rfl) (fun _ => rfl) d (measP w) other hbase hR₀ hp hH hK hW hE δ hδ hsmall hd Q
    hpin hscale (fun x => by change ‖(q y₀).2‖ + 3 * (B.bound * (T - (-Tbar))) + 2*K +
      ‖(base z).2.2‖ + (∫ t in Icc (-Tbar) T, ‖g₀.force z t‖) ≤ W
                             ; unfold g₀ G₀ at *; linarith) opp
    (fun t ht => by
      have h : ‖(X y₀ opp t).2‖ ≤ W := (hspeed₀ _ ht).2
      rw [fixed _ hop] at h
      exact h)
    (fun y => (signs y).1) (fun y => (signs y).2) (fun y _ => off a ha y)
    (fun y _ => other z (by
      have p := (treeParent_spec U hU root z hz).2
      have r := (treeParent_spec U hU root w hw).2
      rw [hnext] at p
      rw [hparent] at r
      rintro rfl
      omega) (by
      have p := (treeParent_spec U hU root z hz).2
      rw [hnext] at p
      rintro rfl
      omega) y)
    htime hT gate hmGate hcGate hEquiv hside htol
  have eq : gap = fun y t => ‖(X y z t).1 -
      (roughOrbit U hU root B G₀ h0 α base opp t).1‖ := by
    funext y t
    unfold gap
    rw [fixed _ hop]
  unfold hit
  rw [eq]
  exact b

end CoulombR3.Section2
