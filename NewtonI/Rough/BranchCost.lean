import NewtonI.Rough.InteriorProduct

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
set_option maxHeartbeats 5200000 in
theorem branch {G : Type u} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (rot : Measure G) [IsProbabilityMeasure rot] [Measure.IsMulLeftInvariant rot]

    (A : G → R3 →L[ℝ] R3) (act : G × RoughPin → RoughPin) (hact : Measurable act)
    (hRot : ∀ r x, act (r,x) = (x.1,A r x.2.1,A r x.2.2))
    (hOrbit : ∀ u, Measurable fun r => A r u)

    (hmul : ∀ g h u, A (g*h) u = A g (A h u))
    (hiso : ∀ g, Isometry (A g)) (hzero : ∀ g, A g 0 = 0)
    (htrans : ∀ x y : R3, ‖x‖ = ‖y‖ → ∃ g, A g x = y)
    {B : RoughSpatialField} {Tbar T : ℝ} (Hf : RoughShortField B Tbar T)
    (h0 : 0 ∈ Icc (-Tbar) T)
    {P K W M₀ R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hp : 0 < P) (hk : 0 < K) (hw₀ : 0 ≤ W) (hm₀ : 0 ≤ M₀)
    (hb : C + 3 * (B.bound * (T - (-Tbar))) + 2*K + R + K ≤ W) 
    {N Λ : ℝ} (room : Room N Λ B (-Tbar) T) (pΛ : P ≤ Λ) (kΛ : K ≤ Λ)
    (wΛ : W ≤ Λ^15) (mΛ : M₀ ≤ Λ) (rΛ : R ≤ Λ) (cΛ : C ≤ Λ) :
    let δ := roughDelta N
    let D := δ^3
    let p := P * δ ^ (150:ℝ)
    let H := N ^ (-(1/4:ℝ))
    ∀ {V : Type v} [Fintype V] [DecidableEq V] (U : SimpleGraph V) (hU : U.IsTree)
    [DecidableRel U.Adj] (root : V) (α : V → PhasePoint)
    (M : SimpleGraph V) (matchM : ∀ {i j k}, M.Adj i j → M.Adj i k → j = k)
    (pulse : V → RoughPin → ℝ → R3)
    (intP : ∀ i y, IntegrableOn (pulse i y) (Icc (-Tbar) T))
    (measP : ∀ i, Measurable (uncurry (pulse i)))
    (ν : V → Measure RoughPin) [∀ i, IsFiniteMeasure (ν i)]
    (mass : ∀ x, ν x univ ≤ ENNReal.ofReal M₀)
    (μ : V → Measure R3) [∀ i, IsProbabilityMeasure (μ i)]
    (L : ℝ≥0∞)
    (free : V → Prop) [DecidablePred free] (fixed : {i // ¬ free i} → RoughPin)
    (dom : ∀ x, free x → ν x ≤ L • (((volume : Measure ℝ).restrict (Icc (-Tbar) T)).prod
      ((μ x).prod (roughPinVelocityLaw R))))
    (opp : V) (n : ℕ) (path : Fin (n+1) → V) (i : Fin n) (r : Fin 4)
    (Q : RoughPin → ℝ) (E : Set (V → RoughPin)) (he : MeasurableSet E),
    let c := fun j : Fin n => path j.succ
    let hard := fun j : Fin n => M.Adj (path j.castSucc) (c j)
    let τ := fun (p : V → RoughPin) j => (p (c j)).1
    let w := path (Fin.last n)
    let X := roughOrbit U hU root B (roughIncident U hU root M (a := -Tbar) (b := T) pulse intP) h0 α
    (∀ j, free (c j)) →
    (∀ j, c j ∉ (treePath U hU root opp).support) →
    ∀ depth : ∀ j, 0 < U.dist root (c j),
    (∀ j, treeParent U hU root (c j) (depth j) = path j.castSucc) →
    (∀ j, hard j → ∀ g, MeasurePreserving (fun x => act (g,x)) (roughInteriorLaw δ T (ν (c j))) (roughInteriorLaw δ T (ν (c j)))) →
    (∀ u ∈ E, ∀ j, τ u j ∈ Icc (-Tbar) T ∧ ‖(u (c j)).2.2‖ ≤ R ∧
      ∀ l, roughChild U hU root M (c j) l → (∫ t in Icc (-Tbar) T, ‖pulse l (u l) t‖) ≤ K) →
    (∀ u ∈ E, ∀ j l, j ≠ l → δ ≤ |τ u j - τ u l|) →
    (∀ u ∈ E, ∀ j, hard j → let y := u (c j)
      y.1 ∈ Icc (-δ) T ∧ y ∉ roughShortHardWindows T δ K ∧
      Q y ≤ 1 ∧ ‖y.2.1‖ ≤ p ∧
      ‖y.2.1‖ + ‖y.2.2‖ + (∫ t in Icc (-Tbar) T, ‖pulse (c j) y t‖) ≤ K * Q y) →
    (∀ u ∈ E, ∀ j, hard j → let y := u (c j)
      y.1 ∈ Icc δ (T-δ) → ∀ d, d = H ∨ d = -H →
      (∫ t in {t ∈ Icc (-Tbar) T | H ≤ |t-y.1|}, ‖pulse (c j) y t‖) ≤ K*H ∧
      Q y / K ≤ ‖roughKick (pulse (c j)) d y‖) →
    (∀ u ∈ E, ∀ t ∈ Icc (-Tbar) T, (∀ j, ‖(X u (path j) t).2‖ ≤ C) ∧ ‖(X u opp t).2‖ ≤ C) →
    (∀ j, hard j → ∀ r x u, update u (c j) (act (r,x)) ∈ E →
      ∀ t, pulse (c j) (act (r,x)) t = A r (pulse (c j) x t)) →
    (∀ u ∈ E, ∃ t ∈ Icc 0 T, ‖(X u w t).1 - (X u opp t).1‖ ≤ p ∧
      roughCase τ hard δ i r u t) →
    ∃ x : Subtype free,
    Measure.pi (fun j : Subtype free => ν j) (roughPinSection free fixed E) ≤
      (roughOrdinaryPrice L T Tbar C p D + ENNReal.ofReal δ) *
      ∏ j ∈ Finset.univ.erase x, ν j.val univ := by
  let F := Real.exp (max 1 B.lip * (T - (-Tbar)))
  have small := cases_small room.toLarge P F hp pΛ (Real.exp_pos _).le room.step
  intro δ D p H V _ _ U hU _ root α M matchM pulse intP measP ν _ mass μ _ L free _ fixed dom
    opp n path i r Q E he c hard τ w X fr outside depth par inv time sep pin kick speed equiv hit
  have term := interior_terminal.{u,v} rot A act hact hRot hOrbit hmul hiso hzero htrans
    Hf h0 hp hk hw₀ hm₀ room pΛ kΛ wΛ mΛ (V:=V)
  have succ := interior_successor.{u,v} rot A act hact hRot hOrbit hmul hiso hzero htrans
    Hf h0 hp hk hw₀ hm₀ room pΛ kΛ wΛ mΛ (V:=V)
  obtain ⟨hd,hd1,hH,hHD,hDd,hp',hpd,hsq,h₂,h₃⟩ := small
  have hpD : p ≤ D := hpd.trans (pow_le_pow_of_le_one hd.le hd1 (by norm_num))
  let g := roughIncident U hU root M (a := -Tbar) (b := T) pulse intP
  have fix (j) (hj : ¬hard j) (u : V → RoughPin) (y : RoughPin) :
      g (update u (c j) y) = g u := by
    apply (roughIncident_inputs U hU root M pulse intP measP).1
    intro x hx hh
    apply update_of_ne
    rintro rfl
    rw [par] at hh
    exact hj hh
  have sp (u) (hu : u ∈ E) (t) (ht : t ∈ Icc (-Tbar) T) :
      ‖(X u w t).2‖ ≤ C ∧ ‖(X u opp t).2‖ ≤ C :=
    ⟨(speed u hu t ht).1 _,(speed u hu t ht).2⟩
  have endeq (l : Fin n) (hel : l.val+1 = n) : w = c l :=
    congrArg path (Fin.ext hel.symm)
  have prior (j l : Fin n) (hj : j.val+1 = l.val) :
      treeParent U hU root (c l) (depth l) = c j :=
    (par l).trans (congrArg path (Fin.ext hj.symm))
  by_cases ne : E.Nonempty
  case neg =>
    rw [Set.not_nonempty_iff_eq_empty.mp ne]
    exact ⟨⟨c i,fr i⟩,by simp [roughPinSection]⟩
  obtain ⟨u₀,hu₀⟩ := ne
  obtain ⟨t₀,_,_,_,b₀,stop₀,route₀⟩ := hit u₀ hu₀
  by_cases hr : r = 0
  · have hi : ¬ hard i := by simpa [RoughShortRoute,hr] using route₀
    refine ⟨⟨c i,fr i⟩,le_trans (rough_ordinary_case U hU root g h0 α Hf (depth i)
      (w := w) (outside i) (fix i hi) hp' hpD hC hR he ν (μ _) (dom _ (fr i)) free (fr i) fixed sp ?_)
      (mul_le_mul' le_self_add le_rfl)⟩
    by_cases last : i.val+1 = n
    · refine Or.inl ⟨endeq i last,?_⟩
      intro u hu
      obtain ⟨t,ht,gap,hfar,_⟩ := hit u hu
      exact ⟨t,ht,by rw [abs_sub_comm]; exact hfar.le,gap⟩
    obtain ⟨l,hl,hle,_⟩ := rough_stop_next last stop₀
    have hw := endeq l hle
    right; left
    rw [hw]
    refine ⟨depth l,prior i l hl.symm,?_⟩
    intro u hu
    obtain ⟨t,ht,gap,hfar,b,hstop,_⟩ := hit u hu
    obtain ⟨_,near,hsep⟩ := rough_stop_identify hl hstop
    obtain ⟨a,b',c'⟩ := rough_short_successor_clock hd hsq h₂ hsep near
    exact ⟨(time u hu l).1,t,ht,a,by rw [← hw]; exact gap,Or.inr ⟨b',c'⟩⟩
  obtain ⟨hi,j,hj,hj'⟩ := rough_prior_of_route hr route₀
  have pji := prior j i hj
  have hji : j ≠ i := by rintro rfl; omega
  by_cases one : r = 1
  · refine ⟨⟨c j,fr j⟩,le_trans (rough_ordinary_case U hU root g h0 α Hf (depth j)
      (w := w) (outside j) (fix j hj') hp' hpD hC hR he ν (μ _) (dom _ (fr j)) free (fr j) fixed sp ?_)
      (mul_le_mul' le_self_add le_rfl)⟩
    by_cases last : i.val+1 = n
    · right; left
      rw [endeq i last]
      refine ⟨depth i,pji,?_⟩
      intro u hu
      obtain ⟨t,ht,gap,hfar,b,hstop,hroute⟩ := hit u hu
      have mono := rough_prior_times hr hroute hj
      rw [if_pos one] at mono
      rw [rough_stop_end last hstop] at mono
      exact ⟨(time u hu i).1,t,ht,rough_short_predecessor_clock mono
        (by rw [abs_sub_comm]; exact hfar.le),by rw [← endeq i last]; exact gap,Or.inl mono⟩
    obtain ⟨l,hl,hle,_⟩ := rough_stop_next last stop₀
    right; right
    rw [endeq l hle]
    refine ⟨c i,depth i,depth l,pji,prior i l hl.symm,?_⟩
    intro u hu
    obtain ⟨t,ht,gap,hfar,b,hstop,hroute⟩ := hit u hu
    obtain ⟨hb',near,_⟩ := rough_stop_identify hl hstop
    have mono := rough_prior_times hr hroute hj
    rw [if_pos one,hb'] at mono
    obtain ⟨a,b',c'⟩ := rough_short_successor_clock hd hsq h₃ (sep u hu l j (by
      rintro rfl; omega)) near
    exact ⟨(time u hu i).1,(time u hu l).1,mono,t,ht,a,by rw [← endeq l hle]; exact gap,b',c'⟩
  let d := if r = 2 then H else -H
  have hds : d = H ∨ d = -H := by unfold d; split <;> simp
  have adj : M.Adj (c j) (c i) := by
    rw [← pji,par]; exact hi
  have hcw : C ≤ W := by
    have h₁ := B.bound_nonneg
    have h₂' := sub_nonneg.mpr (h0.1.trans h0.2)
    nlinarith
  have hsp (u) (hu : u ∈ E) (t) (ht : t ∈ Icc (-Tbar) T) :
      ‖(X u (c j) t).2‖ ≤ C ∧ ‖(X u opp t).2‖ ≤ W :=
    ⟨(speed u hu t ht).1 _,(speed u hu t ht).2.trans hcw⟩
  refine ⟨⟨c i,fr i⟩,le_trans ?_ (mul_le_mul' le_add_self le_rfl)⟩
  by_cases last : i.val+1 = n
  · refine term U hU root α M matchM pulse intP measP (depth j) (depth i) pji adj
      ν (mass _) (inv i hi) free (fr i) fixed opp (outside j) d hds Q C (by linarith) E he
      (fun u hu => (time u hu j).1) (fun u hu => pin u hu i hi)
      (fun u hu h => kick u hu i hi h d hds) hsp (equiv i hi) ?_
    intro u hu
    obtain ⟨t,ht,gap,hfar,b,hstop,hroute⟩ := hit u hu
    have hfar' : D ≤ |t-τ u i| := by rw [abs_sub_comm]; exact hfar.le
    rw [rough_stop_end last hstop] at hroute
    exact ⟨t,ht,hfar',by rw [← endeq i last]; exact gap,
      rough_rotated_side hr one hroute hj hH ((hHD.trans hDd).trans (sep u hu j i hji))
        (hHD.trans hfar')⟩
  obtain ⟨l,hl,hle,_⟩ := rough_stop_next last stop₀
  refine succ U hU root α M matchM pulse intP measP (depth j) (depth i) pji adj
    (depth l) (prior i l hl.symm) ν (mass _) (inv i hi) free (fr i) fixed opp (outside j) d hds Q
    C R hb E he (fun u hu => ⟨(time u hu j).1,time u hu l⟩) (fun u hu => pin u hu i hi)
    (fun u hu h => kick u hu i hi h d hds) hsp (equiv i hi) ?_
  intro u hu
  obtain ⟨t,ht,gap,hfar,b,hstop,hroute⟩ := hit u hu
  obtain ⟨hb',near,hsep⟩ := rough_stop_identify hl hstop
  rw [hb'] at hroute
  obtain ⟨a,b',c'⟩ := rough_short_successor_clock hd hsq h₂ hsep near
  exact ⟨t,ht,a,by rw [← endeq l hle]; exact gap,b',c',
    rough_rotated_side hr one hroute hj hH ((hHD.trans hDd).trans (sep u hu j i hji))
      ((hHD.trans hDd).trans hsep)⟩
end
end NewtonI.Rough

