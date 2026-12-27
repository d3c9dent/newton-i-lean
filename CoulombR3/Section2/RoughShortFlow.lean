import CoulombR3.Section2.RoughActualHit
import CoulombR3.Section2.Kernels

open Set MeasureTheory
open scoped Interval

namespace CoulombR3.Section2
open CoulombR3.Section1

/-- The time-dependent Lipschitz budget used in the short-path
position estimate. Additive frozen forces cancel in differences. -/
structure RoughShortField (B : RoughSpatialField) (Tbar T : ℝ) where
  drift : ℝ → ℝ
  tbar_pos : 0 < Tbar
  tbar_le : Tbar ≤ T
  T_le : T ≤ 1
  nonneg : ∀ t, 0 ≤ drift t
  zero_neg : ∀ t < 0, drift t = 0
  integrable : IntegrableOn drift (Icc 0 T) volume
  budget : ∫ t in Icc 0 T, (t + Tbar) * drift t ≤ 1 / 16
  bound : ∀ t ∈ Icc (-Tbar) T, ∀ x y,
    ‖B.value t x - B.value t y‖ ≤ drift t * ‖x - y‖

private abbrev Position := ContinuousLinearMap.fst ℝ R3 R3
private abbrev Velocity := ContinuousLinearMap.snd ℝ R3 R3

/-- The exact difference of two integral flow trajectories launched
on a leg with the same additive forcing. -/
theorem RoughSpatialField.short_difference (B : RoughSpatialField)
    {a b s : ℝ} (hs : s ∈ Icc a b) {g : ℝ → R3} (hg : IntegrableOn g (Icc a b))
    (q q' : PhasePoint) :
    let F := (B.flow hs hg).atPhase
    let P (t : ℝ) := F q t - F q' t
    let A (t : ℝ) := B.value t (F q t).1 - B.value t (F q' t).1
    ContinuousOn P (Icc a b) ∧ IntegrableOn A (Icc a b) ∧
    ∀ u ∈ Icc a b, ∀ t ∈ Icc a b,
      P t - P u = ∫ r in u..t, ((P r).2, A r) := by
  intro F P A
  have hc (v : PhasePoint) : ContinuousOn (F v) (Icc a b) := (B.flow hs hg).continuousOn v
  have hi (v : PhasePoint) := B.phase_integrable hg (hc v)
  have hdiff : (fun r => B.phase g r (F q r) - B.phase g r (F q' r)) =
      fun r => ((P r).2, A r) := by
    funext r
    apply Prod.ext
    · rfl
    · change B.value r (F q r).1 + g r - (B.value r (F q' r).1 + g r) = _
      exact add_sub_add_right_eq_sub ..
  have hall : IntegrableOn (fun r => ((P r).2, A r)) (Icc a b) := hdiff ▸ (hi q).sub (hi q')
  refine ⟨(hc q).sub (hc q'),hall.snd,?_⟩
  intro u hu t ht
  have he (v : PhasePoint) : F v t = F v u + ∫ r in u..t, B.phase g r (F v r) := (B.flow hs hg).restart_equation hs (fun _ h => B.phase_integrable hg h) v hu ht
  change (F q t - F q' t) - (F q u - F q' u) = _
  rw [he q,he q']
  change ((F q u + _) - (F q' u + _)) - (F q u - F q' u) = _
  rw [show ∀ x y z w : PhasePoint, (x + y - (z + w)) - (x - z) = y - w from by intros; abel]
  rw [← intervalIntegral.integral_sub
    ((hi q).mono_set (uIcc_subset_Icc hu ht)).intervalIntegrable
    ((hi q').mono_set (uIcc_subset_Icc hu ht)).intervalIntegrable, hdiff]

private theorem rough_short_components {a b : ℝ} {P : ℝ → PhasePoint} {A : ℝ → R3}
    (hp : ContinuousOn P (uIcc a b)) (ha : IntegrableOn A (uIcc a b))
    (he : ∀ t ∈ uIcc a b, P t - P a = ∫ r in a..t, ((P r).2, A r)) :
    ∀ t ∈ uIcc a b, (P t).1 - (P a).1 = ∫ r in a..t, (P r).2 ∧
      (P t).2 - (P a).2 = ∫ r in a..t, A r := by
  intro t ht
  have hI : IntegrableOn (fun r => ((P r).2, A r)) (uIcc a b) :=
    (continuous_snd.comp_continuousOn hp).integrableOn_uIcc.prodMk ha
  have hi := hI.mono_set (uIcc_subset_uIcc_left ht)
  constructor
  · have h := congrArg Position (he t ht)
    rw [← Position.intervalIntegral_comp_comm hi.intervalIntegrable] at h
    exact h
  · have h := congrArg Velocity (he t ht)
    rw [← Velocity.intervalIntegral_comp_comm hi.intervalIntegrable] at h
    exact h

/-- The short-time field budget gives the manuscript's ballistic
lower bound on an actual integral-flow leg with a frozen force. -/
theorem RoughShortField.single_leg {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) {s t : ℝ}
    (hs : s ∈ Icc (-Tbar) T) (ht : t ∈ Icc (-Tbar) T)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc (-Tbar) T)) (x u v : R3) :
    let F := (B.flow hs hg).atPhase
    (14 / 15 : ℝ) * |t - s| * ‖u - v‖ ≤ ‖(F (x,u) t).1 - (F (x,v) t).1‖ := by
  intro F
  let P (r : ℝ) := F (x,u) r - F (x,v) r
  let A (r : ℝ) := B.value r (F (x,u) r).1 - B.value r (F (x,v) r).1
  obtain ⟨hc,hi,he⟩ := B.short_difference hs hg (x,u) (x,v)
  have hsub := uIcc_subset_Icc hs ht
  have hc' : ContinuousOn P (uIcc s t) := hc.mono hsub
  have hi' : IntegrableOn A (uIcc s t) := hi.mono_set hsub
  have he' := rough_short_components hc' hi' (fun r hr => he s hs r (hsub hr))
  have hinit : P s = (0,u-v) := by simp [P,F,(B.flow hs hg).initial hs]
  have hh := lemma_2_1_separation H.tbar_pos H.tbar_le H.T_le H.nonneg H.zero_neg H.integrable H.budget
    hs ht (continuous_fst.comp_continuousOn hc') (continuous_snd.comp_continuousOn hc')
    hi'.intervalIntegrable (congrArg Prod.fst hinit) (congrArg Prod.snd hinit)
    (fun r hr => (he' r hr).1) (fun r hr => (he' r hr).2)
    (fun r hr => H.bound r (hsub hr) _ _)
  have htri := norm_sub_le (P t).1 ((P t).1 - (t - s) • (u - v))
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs] at htri
  change (14 / 15 : ℝ) * |t - s| * ‖u - v‖ ≤ ‖(P t).1‖
  change ‖(P t).1 - (t - s) • (u-v)‖ ≤ |t - s| * ‖u-v‖ / 15 at hh
  linarith only [hh,htri]

private noncomputable def roughPiece {E : Type*} (s m : ℝ) (P Q : ℝ → E) : ℝ → E :=
  by
  classical
  exact fun r => if r ∈ uIcc s m then P r else Q r

/-- Join two integral equations at a time between the launch and the
observation. The state agrees at the join. The right-hand side can
jump there since a single time carries zero Lebesgue measure. -/
private theorem rough_join_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {s m t : ℝ} (hm : m ∈ uIcc s t) (P Q F G : ℝ → E)
    (hasP : ContinuousOn P (uIcc s m)) (hasQ : ContinuousOn Q (uIcc m t))
    (hf : IntegrableOn F (uIcc s m)) (hg : IntegrableOn G (uIcc m t))
    (hj : P m = Q m)
    (he₁ : ∀ r ∈ uIcc s m, P r - P s = ∫ u in s..r, F u)
    (he₂ : ∀ r ∈ uIcc m t, Q r - Q m = ∫ u in m..r, G u) :
    let S := roughPiece s m P Q
    let f := roughPiece s m F G
    ContinuousOn S (uIcc s t) ∧ IntegrableOn f (uIcc s t) ∧
    (∀ r ∈ uIcc s t, S r - S s = ∫ u in s..r, f u) ∧
    S s = P s ∧ S t = Q t := by
  classical
  intro S f
  have hleft (r : ℝ) (hr : r ∈ uIcc s m) : S r = P r := by simp [S,roughPiece,hr]
  have hlF (r : ℝ) (hr : r ∈ uIcc s m) : f r = F r := by simp [f,roughPiece,hr]
  have hinter (r : ℝ) (hr : r ∈ uIcc m t) (hr' : r ∈ uIcc s m) : r = m := by
    rcases mem_uIcc.mp hm with h | h
    · rw [uIcc_of_le h.1] at hr'
      rw [uIcc_of_le h.2] at hr
      exact le_antisymm hr'.2 hr.1
    · rw [uIcc_of_ge h.2] at hr'
      rw [uIcc_of_ge h.1] at hr
      exact le_antisymm hr.2 hr'.1
  have hright (r : ℝ) (hr : r ∈ uIcc m t) : S r = Q r := by
    by_cases h : r ∈ uIcc s m
    · rw [hinter r hr h, hleft _ right_mem_uIcc, hj]
    · simp [S,roughPiece,h]
  have hrG (r : ℝ) (hr : r ∈ uIcc m t) (hn : r ≠ m) : f r = G r :=
    by simp [f,roughPiece,show r ∉ uIcc s m from fun hr' => hn (hinter r hr hr')]
  have hc : ContinuousOn S (uIcc s t) :=
    ((hasP.congr hleft).union_of_isClosed (hasQ.congr hright) isClosed_uIcc isClosed_uIcc).mono
      uIcc_subset_uIcc_union_uIcc
  have hf' : IntegrableOn f (uIcc s m) := hf.congr_fun (fun r hr => (hlF r hr).symm) measurableSet_uIcc
  have hg' : IntegrableOn f (uIcc m t) := by
    apply hg.congr
    filter_upwards [ae_restrict_mem measurableSet_uIcc,
      (Measure.ae_ne volume m).filter_mono MeasureTheory.ae_restrict_le] with r hr hn
    exact (hrG r hr hn).symm
  refine ⟨hc,(hf'.union hg').mono_set uIcc_subset_uIcc_union_uIcc,?_,
    hleft _ left_mem_uIcc,hright _ right_mem_uIcc⟩
  intro r hr
  rw [hleft _ left_mem_uIcc]
  by_cases hl : r ∈ uIcc s m
  · rw [hleft _ hl, he₁ r hl]
    exact intervalIntegral.integral_congr (fun u hu => (hlF u (uIcc_subset_uIcc_left hl hu)).symm)
  · have hR : r ∈ uIcc m t := (uIcc_subset_uIcc_union_uIcc hr).resolve_left hl
    have he : (∫ u in m..r, f u) = ∫ u in m..r, G u := by
      apply intervalIntegral.integral_congr_uIoo
      intro u hu
      exact hrG u (uIcc_subset_uIcc_left hR (uIoo_subset_uIcc_self hu))
        (fun hh => by subst u; exact left_notMem_uIoo hu)
    rw [hright _ hR, ← intervalIntegral.integral_add_adjacent_intervals hf'.intervalIntegrable
      ((hg'.mono_set (uIcc_subset_uIcc_left hR)).intervalIntegrable),
      intervalIntegral.integral_congr (fun u hu => hlF u hu), ← he₁ m right_mem_uIcc,
      he, ← he₂ r hR, hj]
    abel

/-- Monotone transport across a fixed pin preserves ballistic
expansion for the actual position at the end of the second leg. -/
theorem RoughShortField.monotone_pin {B : RoughSpatialField} {Tbar T : ℝ}
    (H : RoughShortField B Tbar T) {s m t : ℝ}
    (hs : s ∈ Icc (-Tbar) T) (hm : m ∈ Icc (-Tbar) T) (ht : t ∈ Icc (-Tbar) T)
    (hmono : m ∈ uIcc s t)
    {g₁ g₂ : ℝ → R3} (hg₁ : IntegrableOn g₁ (Icc (-Tbar) T))
    (hg₂ : IntegrableOn g₂ (Icc (-Tbar) T)) (shift : PhasePoint) (x u v : R3) :
    let F := (B.flow hs hg₁).atPhase
    let G := (B.flow hm hg₂).atPhase
    let U := G (F (x,u) m + shift)
    let V := G (F (x,v) m + shift)
    (14 / 15 : ℝ) * |t - s| * ‖u - v‖ ≤ ‖(U t).1 - (V t).1‖ := by
  intro F G U V
  let P (r : ℝ) := F (x,u) r - F (x,v) r
  let Q (r : ℝ) := U r - V r
  let A₁ (r : ℝ) := B.value r (F (x,u) r).1 - B.value r (F (x,v) r).1
  let A₂ (r : ℝ) := B.value r (U r).1 - B.value r (V r).1
  let L₁ (r : ℝ) : PhasePoint := ((P r).2,A₁ r)
  let L₂ (r : ℝ) : PhasePoint := ((Q r).2,A₂ r)
  obtain ⟨hP,hA₁,hI₁⟩ := B.short_difference hs hg₁ (x,u) (x,v)
  obtain ⟨hQ,hA₂,hI₂⟩ := B.short_difference hm hg₂ (F (x,u) m + shift) (F (x,v) m + shift)
  have hp' : ContinuousOn P (Icc (-Tbar) T) := hP
  have hq' : ContinuousOn Q (Icc (-Tbar) T) := hQ
  have hL₁ : IntegrableOn L₁ (Icc (-Tbar) T) :=
    (continuous_snd.comp_continuousOn hp').integrableOn_Icc.prodMk hA₁
  have hL₂ : IntegrableOn L₂ (Icc (-Tbar) T) :=
    (continuous_snd.comp_continuousOn hq').integrableOn_Icc.prodMk hA₂
  have he : P m = Q m := by
    change P m = (B.flow hm hg₂).atPhase _ m - (B.flow hm hg₂).atPhase _ m
    rw [(B.flow hm hg₂).initial hm,(B.flow hm hg₂).initial hm,add_sub_add_right_eq_sub]
  have hh₁ := uIcc_subset_Icc hs hm
  have hh₂ := uIcc_subset_Icc hm ht
  classical
  let S := roughPiece s m P Q
  let A := roughPiece s m A₁ A₂
  obtain ⟨hc,hi,he',hs',ht'⟩ :=
    rough_join_integral hmono P Q L₁ L₂ (hp'.mono hh₁) (hq'.mono hh₂)
      (hL₁.mono_set hh₁) (hL₂.mono_set hh₂) he
      (fun r hr => hI₁ s hs r (hh₁ hr)) (fun r hr => hI₂ m hm r (hh₂ hr))
  have hf : roughPiece s m L₁ L₂ = fun r => ((S r).2,A r) := by
    funext r
    by_cases hr : r ∈ uIcc s m <;> simp [roughPiece,S,A,L₁,L₂,hr]
  rw [hf] at he'
  have ha : IntegrableOn A (uIcc s t) := by
    rw [hf] at hi
    exact hi.snd
  have hb := rough_short_components hc ha he'
  have hin : S s = (0,u-v) := hs'.trans (by simp [P,F,(B.flow hs hg₁).initial hs])
  have hA (r : ℝ) (hr : r ∈ uIcc s t) : ‖A r‖ ≤ H.drift r * ‖(S r).1‖ := by
    have hr' := uIcc_subset_Icc hs ht hr
    by_cases hs' : r ∈ uIcc s m
    · simpa [roughPiece,A,S,A₁,P,hs'] using H.bound r hr' (F (x,u) r).1 (F (x,v) r).1
    · simpa [roughPiece,A,S,A₂,Q,hs'] using H.bound r hr' (U r).1 (V r).1
  have hbal := lemma_2_1_separation H.tbar_pos H.tbar_le H.T_le H.nonneg H.zero_neg H.integrable H.budget
    hs ht (continuous_fst.comp_continuousOn hc) (continuous_snd.comp_continuousOn hc)
    ha.intervalIntegrable (congrArg Prod.fst hin) (congrArg Prod.snd hin)
    (fun r hr => (hb r hr).1) (fun r hr => (hb r hr).2) hA
  have htri := norm_sub_le (S t).1 ((S t).1 - (t - s) • (u - v))
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs] at htri
  change S t = Q t at ht'
  change (14 / 15 : ℝ) * |t - s| * ‖u - v‖ ≤ ‖(Q t).1‖
  rw [← ht']
  change ‖(S t).1 - (t - s) • (u-v)‖ ≤ |t - s| * ‖u-v‖ / 15 at hbal
  linarith only [hbal,htri]


/-- A finite composition of forced flow maps with common phase translations.
The Boolean flag records whether the joins must be monotone. -/
inductive PhaseChain (B : RoughSpatialField) (a b : ℝ) (ordered : Bool) :
    ℝ → ℝ → ℝ → (PhasePoint → PhasePoint) → Prop
  | leg {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
      {g : ℝ → R3} (hg : IntegrableOn g (Icc a b)) :
      PhaseChain B a b ordered s t |t-s| (fun z => (B.flow hs hg).atPhase z t)
  | join {s m t l r : ℝ} {F G : PhasePoint → PhasePoint}
      (left : PhaseChain B a b ordered s m l F)
      (right : PhaseChain B a b ordered m t r G)
      (shift : PhasePoint) (mono : ordered = true → m ∈ uIcc s t) :
      PhaseChain B a b ordered s t (l+r) (fun z => G (F z + shift))

namespace PhaseChain
variable {B : RoughSpatialField} {a b s t l : ℝ} {F : PhasePoint → PhasePoint} {o : Bool}

theorem both_lip (h : PhaseChain B a b o s t l F) (x y : PhasePoint) :
    ‖F x - F y‖ ≤ ‖x-y‖ * Real.exp (max 1 B.lip * l) ∧
    ‖x-y‖ ≤ ‖F x - F y‖ * Real.exp (max 1 B.lip * l) := by
  induction h generalizing x y with
  | @leg s t hs ht g hg =>
    have bound {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x y : PhasePoint) :=
      (B.flow hs hg).phase_lipschitz hs (zero_le_one.trans (le_max_left ..))
        (fun _ h => B.phase_integrable hg h) (fun t _ => B.phase_lipschitz g t) x y t ht
    refine ⟨bound hs ht x y,?_⟩
    have rev := bound ht hs ((B.flow hs hg).atPhase x t) ((B.flow hs hg).atPhase y t)
    rw [B.flow_restart hs ht hs hg,B.flow_restart hs ht hs hg,
      (B.flow hs hg).initial hs,(B.flow hs hg).initial hs,abs_sub_comm s t] at rev
    exact rev
  | @join s m t l r F G _ _ v _ ih jh =>
    obtain ⟨h1,h2⟩ := ih x y
    obtain ⟨h3,h4⟩ := jh (F x + v) (F y + v)
    rw [add_sub_add_right_eq_sub] at h3 h4
    rw [mul_add,Real.exp_add]
    constructor
    · exact h3.trans ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (mul_assoc ..))
    · rw [mul_comm (Real.exp _) (Real.exp _)]
      exact h2.trans ((mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq (mul_assoc ..))

variable {Tbar T : ℝ}

private theorem glue (H : RoughShortField B Tbar T) (h : PhaseChain B (-Tbar) T true s t l F)
    (x y : PhasePoint) :
    s ∈ Icc (-Tbar) T ∧ t ∈ Icc (-Tbar) T ∧
    ∃ (P : ℝ → PhasePoint) (A : ℝ → R3), ContinuousOn P (uIcc s t) ∧
      IntegrableOn A (uIcc s t) ∧ P s = x-y ∧ P t = F x-F y ∧
      (∀ r ∈ uIcc s t, P r - P s = ∫ z in s..r, ((P z).2,A z)) ∧
      ∀ r ∈ uIcc s t, ‖A r‖ ≤ H.drift r * ‖(P r).1‖ := by
  induction h generalizing x y with
  | @leg s t hs ht g hg =>
    obtain ⟨hc,hi,he⟩ := B.short_difference hs hg x y
    have sub := uIcc_subset_Icc hs ht
    refine ⟨hs,ht,_,_,hc.mono sub,hi.mono_set sub,?_,rfl,
      fun r hr => he s hs r (sub hr),fun r hr => H.bound r (sub hr) _ _⟩
    simp [(B.flow hs hg).initial hs]
  | @join s m t l r F G _ _ v mono ih jh =>
    obtain ⟨hs,_,P,A,hp,ha,ps,pm,pe,pb⟩ := ih x y
    obtain ⟨_,ht,Q,D,hq,hd,qm,qt,qe,qb⟩ := jh (F x + v) (F y + v)
    rw [add_sub_add_right_eq_sub] at qm
    let L := fun z => ((P z).2,A z)
    let R := fun z => ((Q z).2,D z)
    have il : IntegrableOn L (uIcc s m) :=
      (continuous_snd.comp_continuousOn hp).integrableOn_uIcc.prodMk ha
    have ir : IntegrableOn R (uIcc m t) :=
      (continuous_snd.comp_continuousOn hq).integrableOn_uIcc.prodMk hd
    obtain ⟨hc,hi,he,h1,h2⟩ := rough_join_integral (mono rfl) P Q L R hp hq il ir
      (pm.trans qm.symm) pe qe
    let U := roughPiece s m P Q
    let W := roughPiece s m A D
    have eq : roughPiece s m L R = fun z => ((U z).2,W z) := by
      funext z
      by_cases hz : z ∈ uIcc s m <;> simp [roughPiece,U,W,L,R,hz]
    rw [eq] at hi he
    refine ⟨hs,ht,U,W,hc,hi.snd,h1.trans ps,h2.trans qt,he,?_⟩
    intro z hz
    by_cases h : z ∈ uIcc s m
    · simpa [U,W,roughPiece,h] using pb z h
    have h' : z ∈ uIcc m t := by
      simp only [mem_uIcc] at h hz ⊢
      grind
    simpa [U,W,roughPiece,h] using qb z h'

theorem expansion (H : RoughShortField B Tbar T) (h : PhaseChain B (-Tbar) T true s t l F)
    (x u v : R3) :
    (14 / 15 : ℝ) * |t-s| * ‖u-v‖ ≤ ‖(F (x,u)).1 - (F (x,v)).1‖ := by
  obtain ⟨hs,ht,P,A,hc,hi,h0,h1,he,hb⟩ := glue H h (x,u) (x,v)
  have hin : P s = (0,u-v) := h0.trans (by simp)
  have he' := rough_short_components hc hi he
  have hh := lemma_2_1_separation H.tbar_pos H.tbar_le H.T_le H.nonneg H.zero_neg H.integrable H.budget
    hs ht (continuous_fst.comp_continuousOn hc) (continuous_snd.comp_continuousOn hc)
    hi.intervalIntegrable (congrArg Prod.fst hin) (congrArg Prod.snd hin)
    (fun r hr => (he' r hr).1) (fun r hr => (he' r hr).2) hb
  have htri := norm_sub_le (P t).1 ((P t).1 - (t - s) • (u - v))
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs] at htri
  change ‖(P t).1 - (t - s) • (u-v)‖ ≤ |t - s| * ‖u-v‖ / 15 at hh
  rw [h1] at hh htri
  simp only [Prod.fst_sub] at hh htri
  linarith only [hh,htri]
end PhaseChain

end CoulombR3.Section2

