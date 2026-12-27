import NewtonI.Rough.BranchCost

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

universe u v
set_option maxHeartbeats 4800000 in
theorem short {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]

    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)

    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {P K W M₀ R C A₀ q : ℝ} (hA : 1 ≤ A₀) (hq : 0 ≤ q) (hR : 0 < R) (hC : 0 ≤ C) (hp : 0 < P) (hk : 0 < K) (hw₀ : 0 ≤ W) (hm₀ : 1 ≤ M₀)
    (hb : C + 3 * (B.bound * (T - (-Tbar))) + 2*K + R + K ≤ W) 
    {N Λ : ℝ} (room : Room N Λ B (-Tbar) T) (pΛ : P ≤ Λ) (kΛ : K ≤ Λ)
    (wΛ : W ≤ Λ^15) (mΛ : M₀ ≤ Λ) (rΛ : R ≤ Λ) (cΛ : C ≤ Λ)
    (dΛ : A₀ * Real.log N ^ q ≤ Λ) :
    let δ := roughDelta N
    let p := P * δ ^ (150:ℝ)
    let H := N ^ (-(1/4:ℝ))
    let L := ENNReal.ofReal (A₀ * Real.log N ^ q)
    ∀ {V : Type v} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (α : V → PhasePoint)
    (M : SimpleGraph V) (matchM : ∀ {i j k}, M.Adj i j → M.Adj i k → j = k)
    (pulse : V → RoughPin → ℝ → R3)
    (intP : ∀ i y, IntegrableOn (pulse i y) (Icc (-Tbar) T))
    (measP : ∀ i, Measurable (uncurry (pulse i)))
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (mass : ∀ x, ν x univ ≤ ENNReal.ofReal M₀)
    (μ : V → Measure R3) [∀ i, IsProbabilityMeasure (μ i)]
    (free : V → Prop) [DecidablePred free] (fixed : {i // ¬ free i} → RoughPin)
    (dom : ∀ x, free x → ν x ≤ L • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      ((μ x).prod (roughPinVelocityLaw R))))
    (n : Fin 2 → ℕ) (path : (k : Fin 2) → Fin (n k+1) → V)
    (Q : RoughPin → ℝ) (E : Set (V → RoughPin)) (he : MeasurableSet E),
    let c := fun k (i : Fin (n k)) => path k i.succ
    let last := fun k => path k (Fin.last (n k))
    let hard := fun j : Σ k, Fin (n k) => M.Adj (path j.1 j.2.castSucc) (c j.1 j.2)
    let X := roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α
    Fintype.card (Subtype free) ≤ 300 →
    2 ≤ Fintype.card (Σ k, Fin (n k)) →
    path 0 0 = path 1 0 →
    Injective (fun j : Σ k, Fin (n k) => c j.1 j.2) →
    (∀ k j, free (c k j)) →
    (∀ k j, c k j ∉ (treePath U hU root (last (1-k))).support) →
    ∀ depth : ∀ k j, 0 < U.dist root (c k j),
    (∀ k j, treeParent U hU root (c k j) (depth k j) = path k j.castSucc) →
    (∀ i j, hard i → hard j → i = j) →
    (∀ k j, hard ⟨k,j⟩ → ∀ g, MeasurePreserving (fun x => act (g,x)) (roughInteriorLaw δ T (ν (c k j))) (roughInteriorLaw δ T (ν (c k j)))) →
    (∀ u ∈ E, ∀ k j, (u (c k j)).1 ∈ Icc (-Tbar) T ∧ ‖(u (c k j)).2.2‖ ≤ R ∧
      ∀ l, roughChild U hU root M (c k j) l → (∫ t in Icc (-Tbar) T, ‖pulse l (u l) t‖) ≤ K) →
    (∀ u ∈ E, ∀ k j, ‖(u (c k j)).2.1‖ ≤ p) →
    (∀ u ∈ E, ∀ k j, hard ⟨k,j⟩ → let y := u (c k j)
      y.1 ∈ Icc (-δ) T ∧ Q y ≤ 1 ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse (c k j) y t‖) ≤ K * Q y) →
    (∀ u ∈ E, ∀ k j, hard ⟨k,j⟩ → let y := u (c k j)
      y.1 ∈ Icc δ (T-δ) → ∀ d, d = H ∨ d = -H →
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse (c k j) y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse (c k j)) d y‖) →
    (∀ u ∈ E, ∀ k j t, t ∈ Icc (-Tbar) T → ‖(X u (path k j) t).2‖ ≤ C) →
    (∀ k j, hard ⟨k,j⟩ → ∀ r x u, update u (c k j) (act (r,x)) ∈ E →
      (act (r,x)).1 ∈ Icc δ (T-δ) →
      ∀ t, pulse (c k j) (act (r,x)) t = A r (pulse (c k j) x t)) →
    (∀ u ∈ E, ∃ t ∈ Icc 0 T, ‖(X u (last 0) t).1 - (X u (last 1) t).1‖ ≤ p ∧
      ∀ k j, hard ⟨k,j⟩ → Q (u (c k j)) * |(u (c k j)).1-t| ≤
        C * ‖(X u (c k j) t).1 - (X u (path k j.castSucc) t).1‖ + p) →
    Measure.pi (fun j : Subtype free => ν j) (roughPinSection free fixed E) ≤
      ENNReal.ofReal (δ^(1/3:ℝ)) := by
  classical
  have ha := Hf.tbar_pos.le
  have ht := ha.trans Hf.tbar_le
  have price := short_price room.toLarge ht ha hk hC hp hR hA hq hm₀ kΛ cΛ pΛ rΛ mΛ
    (by linarith only [room.span,ha]) (by linarith only [room.span,ht]) room.ball dΛ
  have hn := room.toLarge.ge
  intro δ p H L V _ _ U hU _ root α M matchM pulse intP measP ν _ mass μ _ free _ fixed dom
    n path Q E he c last hard X hc hcard join inj fr out depth par unique inv time offset
    pin kick speed equiv hit
  have pay := branch.{u,v} rot A act hact hRot hOrbit hmul hiso hzero htrans
    Hf h0 hR hC hp hk hw₀ (zero_le_one.trans hm₀) hb room pΛ kΛ wΛ mΛ rΛ cΛ (V:=V)
  have hd : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _
  obtain ⟨hsize,h3,hprice⟩ := price
  let S := Finset.univ.filter free
  have hf (k j) : c k j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fr k j⟩
  let bad := roughShortExcluded S S T δ K
  let I := (Σ k, Fin (n k)) × Fin 4
  let τ := fun k (u : V → RoughPin) j => (u (c k j)).1
  let gap := fun u t => ‖(X u (last 0) t).1 - (X u (last 1) t).1‖
  let test := fun a : I => {u | u ∈ E \ bad ∧ ∃ t ∈ Icc 0 T, gap u t ≤ p ∧
    roughCase (τ a.1.1) (fun j => hard ⟨a.1.1,j⟩) δ a.1.2 a.2 u t}
  let g := roughIncident U hU root M (a := -Tbar) (b := T) pulse intP
  have cover : E ⊆ bad ∪ ⋃ a, test a := by
    intro u hu
    by_cases hx : u ∈ bad
    · exact Or.inl hx
    obtain ⟨t,htt,hgap,hsep⟩ := hit u hu
    have hq' (k j) (hh : hard ⟨k,j⟩) :
        (u (c k j)).1 ∈ Icc (-δ) T ∧ ‖(u (c k j)).2.2‖ ≤ K * Q (u (c k j)) := by
      obtain ⟨ht',_,hh'⟩ := pin u hu k j hh
      have hnn : 0 ≤ ∫ t in Icc (-Tbar) T, ‖pulse (c k j) (u (c k j)) t‖ :=
        integral_nonneg fun _ => norm_nonneg _
      exact ⟨ht',by linarith [norm_nonneg (u (c k j)).2.1]⟩
    obtain ⟨k,i,b,r,hfar,stop,route⟩ := rough_short_route_after_exclusion
      (U := U) (hU := hU) (root := root) (g u) B h0 u α n path join depth par inj S S hf
      hard (fun k j _ => hf k j) hd h3 hC hC hk.le hsize hcard unique hx Q
      (fun k j => (time u hu k j).1) (offset u hu) hq'
      ⟨t,h0.1.trans htt.1,htt.2⟩ (speed u hu) hgap hsep
    exact Or.inr (mem_iUnion.mpr ⟨(⟨k,i⟩,r),⟨hu,hx⟩,t,htt,hgap,hfar,b,stop,route⟩)
  have meas (a : I) : MeasurableSet (test a) := by
    have hg := (roughIncident_inputs U hU root M pulse intP measP).2.1
    have sub : Icc 0 T ⊆ Icc (-Tbar) T := Icc_subset_Icc h0.1 le_rfl
    have hm (x : V) (t : ℝ) (h : t ∈ Icc 0 T) : Measurable fun u => X u x t :=
      B.pulse_flow_measurable (g := fun u => (g u).force x) (hg x)
        (fun u => (g u).integrable x) measurable_const measurable_const (fun _ => h0) (fun _ => sub h)
        (rough_pulse_phase_measurable U hU root g hg B h0 ∅ id (fun _ => α)
          (fun y => measurable_pi_apply y) (fun _ => measurable_const) x)
    have ct (u : V → RoughPin) (x : V) : ContinuousOn (X u x) (Icc 0 T) :=
      ((B.flow h0 ((g u).integrable x)).continuousOn _).mono sub
    exact (roughCase_witness (τ a.1.1) (fun j => hard ⟨a.1.1,j⟩) δ a.1.2 a.2
      (fun j => (measurable_pi_apply _).fst)).hit (gap := gap)
      (he.diff (roughExcl_meas S S T δ K)) ht
      (fun t hh => ((hm _ t hh).fst.sub (hm _ t hh).fst).norm)
      (fun u => ((ct u _).fst.sub (ct u _).fst).norm)
  let sec := roughPinSection free fixed
  let ρ := Measure.pi (fun j : Subtype free => ν j)
  have sub : sec E ⊆ sec bad ∪ ⋃ a, sec (test a) := by
    intro u hu
    rcases cover hu with h|h
    · exact Or.inl h
    obtain ⟨a,h⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨a,h⟩)
  have hm := ENNReal.one_le_ofReal.mpr hm₀
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add
    (rough_window_section ν μ free fixed hc hm mass hd hk hR dom)
    ((measure_iUnion_fintype_le ρ _).trans ?_)).trans hprice))
  have count : Fintype.card I ≤ 1200 := by
    let f := fun j : Σ k, Fin (n k) => (⟨c j.1 j.2,fr j.1 j.2⟩ : Subtype free)
    have hi := (Fintype.card_le_of_injective f
      (fun _ _ h => inj (congrArg Subtype.val h))).trans hc
    unfold I
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right 4 hi
  have hsum := rough_sum_le (a := fun a => ρ (sec (test a))) count
    (b := (roughOrdinaryPrice L T Tbar C p (δ^3) + ENNReal.ofReal δ)*ENNReal.ofReal M₀^300)
  rw [show (1200:ℝ≥0∞) = ↑(1200:ℕ) by norm_num]
  apply hsum
  rintro ⟨⟨k,i⟩,r⟩
  let a : I := (⟨k,i⟩,r)
  obtain ⟨x,bound⟩ := pay U hU root α M matchM pulse intP measP ν mass μ L free fixed dom
    (last (1-k)) (n k) (path k) i r Q (test a) (meas a) (fr k) (out k) (depth k)
    (par k) (inv k) (fun u hu => time u hu.1.1 k)
    (fun u hu j l hne => (rough_short_excluded_clocks hu.1.2 (hf k j) (hf k l)
      (inj.ne (show (Sigma.mk k j : Σ k, Fin (n k)) ≠ ⟨k,l⟩ from
        fun h => hne (Sigma.mk.inj_iff.mp h).2.eq))).le)
    (fun u hu j hh => by
      obtain ⟨tm,hq',data⟩ := pin u hu.1.1 k j hh
      exact ⟨tm,fun h => hu.1.2 (Or.inr (mem_iUnion.mpr ⟨⟨_,hf k j⟩,h⟩)),
        hq',offset u hu.1.1 k j,data⟩)
    (fun u hu => kick u hu.1.1 k)
    (fun u hu t ht' => ⟨fun j => speed u hu.1.1 k j t ht',speed u hu.1.1 _ _ t ht'⟩)
    (fun j hh r' x u hu => by
      apply equiv k j hh r' x u hu.1.1
      have hh' := (pin _ hu.1.1 k j hh).1
      have away : act (r',x) ∉ roughShortHardWindows T δ K := by
        intro h
        apply hu.1.2
        right
        refine mem_iUnion.mpr ⟨⟨_,hf k j⟩,?_⟩
        change update u (c k j) (act (r',x)) (c k j) ∈ roughShortHardWindows T δ K
        rwa [update_self]
      rw [update_self] at hh'
      exact ⟨le_of_not_ge (fun h => away (Or.inl (Or.inl ⟨hh'.1,h⟩))),
        le_of_not_ge (fun h => away (Or.inl (Or.inr ⟨h,hh'.2⟩)))⟩)
    (fun u hu => by
      obtain ⟨t,htt,hh,hr⟩ := hu.2
      refine ⟨t,htt,?_,hr⟩
      change ‖(X u (last k) t).1 - (X u (last (1-k)) t).1‖ ≤ p
      have hgap : ‖(X u (last k) t).1 - (X u (last (1-k)) t).1‖ = gap u t := by
        unfold gap
        fin_cases k
        · rfl
        · exact norm_sub_rev _ _
      exact hgap.trans_le hh)
  exact bound.trans (mul_le_mul' le_rfl (rough_rest_le (fun i : Subtype free => ν i.val) _
    hm (fun i => mass _) hc x))
end
end NewtonI.Rough
