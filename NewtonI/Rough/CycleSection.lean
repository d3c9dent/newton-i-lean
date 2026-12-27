import NewtonI.Rough.FullShort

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
theorem cycle {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]

    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)

    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {P K M₀ R C A₀ q : ℝ} (hA : 1 ≤ A₀) (hq : 0 ≤ q) (hR : 0 < R) (hC : 0 ≤ C) (hp : 0 < P) (hk : 0 < K) (hm₀ : 1 ≤ M₀)
    
    {N Λ : ℝ} (room : Room N Λ B (-Tbar) T) (pΛ : P ≤ Λ) (kΛ : K ≤ Λ)
    (mΛ : M₀ ≤ Λ) (rΛ : R ≤ Λ) (cΛ : C ≤ Λ)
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
    (dom : ∀ x, 0 < U.dist root x → ν x ≤ L • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      ((μ x).prod (roughPinVelocityLaw R))))
    (valid : V → Set RoughPin) (mv : ∀ x, MeasurableSet (valid x))
    (Q : V → RoughPin → ℝ) (mq : ∀ x, Measurable (Q x))
    (support : ∀ x y, y ∈ valid x → y.1 ∈ Icc (-Tbar) T ∧ ‖y.2.2‖ ≤ R)
    (inv : ∀ x y, roughChild U hU root M x y → ∀ g,
      MeasurePreserving (fun p => act (g,p)) (roughInteriorLaw δ T (ν y)) (roughInteriorLaw δ T (ν y)))
    (pin : ∀ x y, roughChild U hU root M x y → ∀ z ∈ valid y,
      z.1 ∈ Icc (-δ) T ∧ Q y z ≤ 1 ∧
      ‖z.2.1‖ + ‖z.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse y z t‖) ≤ K * Q y z)
    (kick : ∀ x y, roughChild U hU root M x y → ∀ z ∈ valid y, z.1 ∈ Icc δ (T-δ) →
      ∀ d, d = H ∨ d = -H →
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-z.1|}, ‖pulse y z t‖) ≤ K*H ∧
      Q y z / K ≤ ‖roughKick (pulse y) d z‖)
    (equiv : ∀ x y, roughChild U hU root M x y → ∀ r z, act (r,z) ∈ valid y →
      (act (r,z)).1 ∈ Icc δ (T-δ) → ∀ t, pulse y (act (r,z)) t = A r (pulse y z t))
    (l r : V), l ≠ r → ¬ U.Adj l r → chordCycleLen U s(l,r) ≤ 300 →
    roughOneHard U hU root M s(l,r) →
    let free := roughPathPin U hU root s(l,r)
    let g := roughIncident U hU root M (a := -Tbar) (b := T) pulse intP
    ∀ fixed, Measure.pi (fun j : Subtype free => ν j)
      (roughPinSection free fixed (roughCycleTest U hU root M B g h0 α valid Q C p l r)) ≤
      ENNReal.ofReal (δ^(1/3:ℝ)) := by
  classical
  let W := C + 3 * (B.bound * (T - (-Tbar))) + 2*K + R + K
  have hw : 0 ≤ W := by
    have h := B.bound_nonneg
    have ht := sub_nonneg.mpr (h0.1.trans h0.2)
    unfold W
    positivity
  have hn := room.toLarge.ge
  intro δ p H L V _ _ U hU _ root α M matchM pulse intP measP ν _ mass μ _ dom valid mv Q mq
    support inv pin kick equiv l r hne hna hlen one free g fixed
  have pay := short.{u,v} rot A act hact hRot hOrbit hmul hiso hzero
    htrans Hf h0 hA hq hR hC hp hk hw hm₀ le_rfl room pΛ kΛ
    (room.speed h0 hC hk hR cΛ kΛ rΛ) mΛ rΛ cΛ dΛ (V:=V)
  let E := roughCycleTest U hU root M B g h0 α valid Q C p l r
  have ht := Hf.tbar_pos.le.trans Hf.tbar_le
  have hp' : 0 ≤ p := mul_nonneg hp.le (Real.rpow_nonneg
    (Real.rpow_nonneg (zero_le_one.trans hn) _) _)
  have me : MeasurableSet E := roughCycleTest_measurable U hU root M B g h0 α valid Q C p l r
    (roughIncident_inputs U hU root M pulse intP measP).2.1 mv mq ht hp' one
  obtain ⟨n,path,el,er,card,join,inj,mem,out,depth,par⟩ := rough_fork U hU root l r hne hna
  let c := fun k (i : Fin (n k)) => path k i.succ
  have fr (k j) : free (c k j) :=
    ⟨mem _ _,depth k j,by rw [par]; exact mem _ _⟩
  have edge (k j) (h : M.Adj (path k j.castSucc) (c k j)) :
      roughOnHard U hU root M s(l,r) (path k j.castSucc) (c k j) :=
    ⟨⟨depth k j,par k j,h⟩,mem _ _,mem _ _⟩
  obtain ⟨q',eq⟩ : ∃ q' : RoughPin → ℝ, ∀ x y, roughOnHard U hU root M s(l,r) x y → q' = Q y := by
    by_cases h : ∃ x y, roughOnHard U hU root M s(l,r) x y
    · obtain ⟨x,y,h⟩ := h
      exact ⟨Q y,fun a b hh => congrArg Q (one x y a b h hh)⟩
    exact ⟨fun _ => 0,fun a b hh => (h ⟨a,b,hh⟩).elim⟩
  have hc : Fintype.card (Subtype free) ≤ 300 := by
    let f (x : Subtype free) : ↥(chordCycleVerts U hU s(l,r)) := ⟨x.val,x.property.1⟩
    have h := Fintype.card_le_of_injective f
      (fun x y he => Subtype.ext (congrArg (fun i : ↥(chordCycleVerts U hU s(l,r)) => i.val) he))
    rw [Fintype.card_coe] at h
    exact h.trans ((chordCycleVerts_card_le U hU _).trans hlen)
  refine pay U hU root α M matchM pulse intP measP ν mass μ free fixed (fun x hx => dom _ hx.2.choose)
    n path q' E me hc card join inj fr out depth par ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hi hj
    exact inj (one _ _ _ _ (edge i.1 i.2 hi) (edge j.1 j.2 hj))
  · intro k j hh
    exact inv _ _ (edge k j hh).1
  · intro u hu k j
    obtain ⟨tm,vel⟩ := support _ _ (hu.1 _ (fr k j))
    refine ⟨tm,vel,?_⟩
    intro y hy
    obtain ⟨_,hq',h⟩ := pin _ _ hy _ (hu.2.1 _ (mem k j.succ) y hy)
    linarith [mul_le_of_le_one_right hk.le hq',norm_nonneg (u y).2.1,norm_nonneg (u y).2.2]
  · exact fun u hu k j => hu.2.2.2.1 _ (fr k j)
  · intro u hu k j hh
    rw [eq _ _ (edge k j hh)]
    exact pin _ _ (edge k j hh).1 _ (hu.1 _ (fr k j))
  · intro u hu k j hh
    rw [eq _ _ (edge k j hh)]
    exact kick _ _ (edge k j hh).1 _ (hu.1 _ (fr k j))
  · exact fun u hu k j => hu.2.2.1 _ (mem k j)
  · intro k j hh a z u hu
    have hz := hu.1 _ (fr k j)
    rw [update_self] at hz
    exact equiv _ _ (edge k j hh).1 a z hz
  · intro u hu
    obtain ⟨t,htt,gap,sep⟩ := hu.2.2.2.2
    refine ⟨t,htt,?_,?_⟩
    · rw [el,er]
      exact gap
    · intro k j hh
      rw [eq _ _ (edge k j hh),abs_sub_comm,norm_sub_rev]
      exact sep _ _ (edge k j hh)
end
end NewtonI.Rough
