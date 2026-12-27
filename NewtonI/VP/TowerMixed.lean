import NewtonI.VP.TowerPhase

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
TowerMixed, TowerTotal, TowerClassical. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- TowerMixed -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard.Tower
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

variable {T R : ℝ} {f : ℝ → PhasePoint → Y}
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

theorem Q.dx (h : Q n T f) (ht : 0 < T) (b : CompactJet R C T f) :
    Q n T (fun t => fderiv ℝ (f t)) := by
  have sp (k : ℕ) : S k T (fun t => fderiv ℝ (f t)) := by
    have hh := h.space (k+1)
    rw [S] at hh
    exact hh.2.2
  induction n generalizing f C with
  | zero => exact sp
  | succ n ih =>
    obtain ⟨a,d,e,j⟩ := h
    obtain ⟨M,m⟩ := time_box ht b e (j.space 0).cont
    refine ⟨sp,_,commute b m e (a 1) (j.space 1),ih j m ?_⟩
    intro k
    have hh := j.space (k+1)
    rw [S] at hh
    exact hh.2.2

theorem S.field (h : S n T f) (b : CompactJet R C T f) (A : R3 →L[ℝ] Y →L[ℝ] Z) :
    S n T (convK A f) := by
  induction n generalizing Y Z C with
  | zero => rw [S]; exact b.joint A
  | succ n ih =>
    rw [S] at h
    have df := fun t ht x => (h.2.1 t ht x).hasFDerivAt
    obtain ⟨M,m⟩ := derivative_box b df h.2.2.cont
    exact buildS (b.joint A) (fun t ht => (Scaled.raiseC b (le_max_left C M)).deriv A df
      (Scaled.raiseC m (le_max_right C M)) ht) (ih h.2.2 m (liftK A))

theorem Q.field (h : Q n T f) (ht : 0 < T) (b : CompactJet R C T f)
    (A : R3 →L[ℝ] Y →L[ℝ] Z) : Q n T (convK A f) := by
  induction n generalizing f C with
  | zero => exact fun k => (h.space k).field b A
  | succ n ih =>
    obtain ⟨a,d,e,j⟩ := h
    obtain ⟨M,m⟩ := time_box ht b e (j.space 0).cont
    refine ⟨fun k => (a k).field b A,_,?_,ih j m⟩
    intro t ht' x
    have hi := Ioo_subset_Icc_self ht'
    have hn := Ioo_mem_nhds ht'.1 ht'.2
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r => term A f r x) (F' := fun r => term A d r x) hn
      (Eventually.mono hn (fun r hr => b.meas A (Ioo_subset_Icc_self hr) x))
      (b.int A hi x) (m.meas A hi x)
      (Eventually.of_forall fun z r hr => m.dom A (Ioo_subset_Icc_self hr) (by simp : dist x x ≤ 1) z)
      (major_int R _ x) (Eventually.of_forall ?_)).2
    intro z r hr
    exact (A (coulombK z.1)).hasFDerivAt.comp_hasDerivAt r (e r hr (flipAt x z))

theorem mixed (P : ClassicalDensity T) (ht : 0 < T) (hp : Jet.Smooth (P.f 0)) (k : ℕ) :
    Q k T P.f := by
  have sp (i : ℕ) : S i T P.f := by
    obtain ⟨_,b⟩ := of_smooth hp i
    obtain ⟨_,j⟩ := global_bound (first P) b
    exact J.space j P.fc
  induction k with
  | zero => exact sp
  | succ k ih =>
    have hf : Q k T (selfField P.f) := by
      rw [selfField_eq]
      exact ih.field ht P.jet attractiveK
    let A := (inl ℝ R3 R3).comp (snd ℝ R3 R3)
    have v : Q k T (Box.vector P.f) := by
      have eq : Box.vector P.f = fun t z => A z + inr ℝ R3 R3 (selfField P.f t (fst ℝ R3 R3 z)) := by
        funext t z
        simp [A,Box.vector]
      rw [eq]
      exact (steady k A.contDiff).plus (hf.pre _ _)
    refine ⟨sp,_,?_,(ih.dx ht P.jet).bil v (-(ContinuousLinearMap.id ℝ (PhasePoint →L[ℝ] ℝ)))⟩
    intro t he z
    have h1 := (P.derivative t he z).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
    have h2 : HasFDerivAt (P.f t) ((P.df t z).comp (inr ℝ ℝ PhasePoint)) z :=
      (P.derivative t he z).comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))
    change HasDerivAt _ (-(fderiv ℝ (P.f t) z (Box.vector P.f t z))) t
    rw [h2.fderiv]
    have eq : P.df t z (1,0) = -(P.df t z (0,Box.vector P.f t z)) := by
      rw [eq_neg_iff_add_eq_zero,← map_add]
      simpa [Box.vector] using P.vlasov t he z
    exact eq ▸ h1
end
end NewtonI.VP.Picard.Tower
end

/- TowerTotal -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard.Tower
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

open Asymptotics
variable {T : ℝ} {f d : ℝ → X → Y} [FiniteDimensional ℝ Y]
def totalMap (v : Y) (A : X →L[ℝ] Y) : (ℝ × X) →L[ℝ] Y :=
  (fst ℝ ℝ X).smulRight v + A.comp (snd ℝ ℝ X)

theorem total (hf : S 1 T f) (hd : S 0 T d) (e : DT T f d)
    (p : ℝ × X) (hp : p ∈ Icc 0 T ×ˢ (univ : Set X)) :
    HasFDerivWithinAt (uncurry f) (totalMap (d p.1 p.2) (fderiv ℝ (f p.1) p.2))
      (Icc 0 T ×ˢ univ) p := by
  have hc := hf.cont
  have hdc := hd.cont
  rw [S] at hf
  have hx := ((hf.2.1 _ hp.1 p.2).hasFDerivAt.comp p
    (snd ℝ ℝ X).hasFDerivAt).hasFDerivWithinAt (s := Icc 0 T ×ˢ univ)
  have ht : (fun q : ℝ × X => f q.1 q.2 - f p.1 q.2 - (q.1-p.1) • d p.1 p.2)
      =o[𝓝[Icc 0 T ×ˢ univ] p] (fun q => q-p) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    obtain ⟨δ,hd',hδ⟩ := Metric.continuousWithinAt_iff.mp (hdc p hp) ε hε
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hd')] with q hq hqp
    have sub := uIcc_subset_Icc hp.1 hq.1
    have ii (a b : ℝ) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
        IntervalIntegrable (fun r => d r q.2) volume a b :=
      ContinuousOn.intervalIntegrable ((slice hdc q.2).mono (uIcc_subset_Icc ha hb))
    have ho : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hp.1.1.trans hp.1.2⟩
    have eq : f q.1 q.2 - f p.1 q.2 = ∫ r in p.1..q.1, d r q.2 := by
      rw [primitive_time hc hdc e hq.1 q.2, primitive_time hc hdc e hp.1 q.2,
        ← intervalIntegral.integral_add_adjacent_intervals (ii _ _ ho hp.1) (ii _ _ hp.1 hq.1)]
      abel
    rw [eq,← intervalIntegral.integral_const,← intervalIntegral.integral_sub
      (ii _ _ hp.1 hq.1) intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) ?_).trans ?_
    · intro r hr
      have hr' := uIoc_subset_uIcc hr
      have hq' := mem_ball.mp hqp
      rw [Prod.dist_eq,max_lt_iff] at hq'
      have hw : dist (r,q.2) p < δ := by
        rw [Prod.dist_eq,max_lt_iff]
        refine ⟨?_,hq'.2⟩
        simp only [Real.dist_eq,abs_lt] at hq' ⊢
        rcases mem_uIcc.mp hr' with h|h <;> constructor <;> linarith [h.1,h.2,hq'.1.1,hq'.1.2]
      exact (show ‖d r q.2 - d p.1 p.2‖ < ε by
        rw [← dist_eq_norm]; exact hδ ⟨sub hr',trivial⟩ hw).le
    · exact mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_left ..) hε.le
  apply hasFDerivWithinAt_iff_isLittleO.mpr
  refine (ht.add hx.isLittleO).congr_left ?_
  intro q
  simp only [uncurry,comp_apply,totalMap,add_apply,smulRight_apply,ContinuousLinearMap.comp_apply,
    show (fst ℝ ℝ X) (q-p) = q.1-p.1 from rfl]
  abel

theorem regular {u : ℝ → PhasePoint → Y} {R : ℝ} (hT : 0 < T)
    (b : CompactJet R C T u) (h : Q n T u) :
    ContDiffOn ℝ n (uncurry u) (Icc 0 T ×ˢ univ) := by
  induction n generalizing Y C with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (h.space 0).cont
  | succ n ih =>
    have j := h.space 1
    have k := h.lower
    have l := j
    rw [S] at l
    obtain ⟨B,H⟩ := derivative_box b (fun t ht x => (l.2.1 t ht x).hasFDerivAt) l.2.2.cont
    have h1 := ih H (k.dx hT b)
    obtain ⟨_,v,e,a⟩ := h
    obtain ⟨M,m⟩ := time_box hT b e (a.space 0).cont
    have h2 := ih m a
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)]
    refine ⟨by simp,_,?_,total j (a.space 0) e⟩
    change ContDiffOn ℝ _ (fun p => totalMap (uncurry v p)
      (uncurry (fun t => fderiv ℝ (u t)) p)) _
    unfold totalMap
    fun_prop

theorem smooth (P : ClassicalDensity T) (ht : 0 < T) (hp : Jet.Smooth (P.f 0)) :
    ContDiffOn ℝ ∞ (uncurry P.f) (Icc 0 T ×ˢ univ) :=
  contDiffOn_infty.mpr fun k => regular ht P.jet (mixed P ht hp k)
end
end NewtonI.VP.Picard.Tower
end

/- TowerClassical -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard.Tower
open ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

variable {T : ℝ}

theorem upgrade (I : Initial) (P : First T) (ht : 0 < T) (he : P.f 0 = I.p) :
    ∃ U : ClassicalDensity T, U.f = P.f := by
  obtain ⟨m,b⟩ := initial_bounds I 2
  obtain ⟨_,j⟩ := global_bound P (M := m) (n := 2) (by rwa [he])
  have s := J.space j P.fc
  rw [S] at s
  have k := s.2.2
  rw [S] at k
  have reg : PhaseRegular T P.f :=
    ⟨fun t h => s.2.1 t h,k.1,fun t h => k.2.1 t h,k.2.2.cont⟩
  have H := P.shifted (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have eq : First.shift P 0 = P.f := by funext t; simp [First.shift]
  rw [eq,he] at H
  exact H.classical ht I.nn I.prob reg

def smoothSolution (P : ClassicalDensity T) : Prop :=
  ContDiffOn ℝ ∞ (uncurry P.f) (Icc 0 T ×ˢ univ) ∧
  ∀ t ∈ Icc 0 T, ∀ x u v : R3,
    ⟪fderiv ℝ (selfField P.f t) x u,v⟫ = ⟪u,fderiv ℝ (selfField P.f t) x v⟫

theorem from_data (I : Initial) (P : ClassicalDensity T) (ht : 0 < T)
    (he : P.f 0 = I.p) : smoothSolution P := by
  refine ⟨smooth P ht (by rw [he]; exact ⟨I.compact,I.smooth⟩),?_⟩
  intro t h x u v
  rw [(P.de t h x).fderiv]
  exact P.sym t h x u v

theorem unique (I : Initial) (P : ClassicalDensity T) (ht : 0 < T) (he : P.f 0 = I.p)
    (Q : First T) (hq : Q.f 0 = I.p) : ∀ t ∈ Icc 0 T, P.f t = Q.f t := by
  obtain ⟨U,hu⟩ := upgrade I Q ht hq
  rw [← hu] at hq ⊢
  exact classical_unique P U (he.trans hq.symm)

def gradient (f : ℝ → PhasePoint → ℝ) (t : ℝ) :=
  ⨆ x, ‖fderiv ℝ (selfField f t) x‖

/-- A single classical solution on a half-open interval, described on each
closed subinterval. Only first derivatives enter the hypotheses. -/
def extendible (I : Initial) : Prop :=
  ∀ {U : ℝ} (f : ℝ → PhasePoint → ℝ), 0 < U → f 0 = I.p →
    (∀ T : ℝ, 0 < T → T < U → ∃ P : First T, P.f = f) →
    (∃ R : ℝ, ∀ t ∈ Ico 0 U, ∀ z, f t z ≠ 0 → ‖z‖ ≤ R) →
    IntegrableOn (gradient f) (Ico 0 U) volume →
    ∃ V : ℝ, U < V ∧ ∃ Q : ClassicalDensity V, smoothSolution Q ∧
      ∀ t ∈ Ico 0 U, Q.f t = f t

theorem continuation (I : Initial) : extendible I := by
  intro U f hu h0 hpre hs hi
  obtain ⟨R,hr⟩ := hs
  have getSolution (T : ℝ) (ht : 0 < T) (hle : T < U) :
      ∃ P : ClassicalDensity T, P.f = f := by
    obtain ⟨F,hF⟩ := hpre T ht hle
    obtain ⟨P,hP⟩ := upgrade I F ht (by rw [hF,h0])
    exact ⟨P,hP.trans hF⟩
  have pos (t : ℝ) (ht : t ∈ Ico 0 U) : 0 ≤ gradient f t := by
    obtain ⟨T,ha,hb⟩ := exists_between ht.2
    obtain ⟨P,hP⟩ := getSolution T (ht.1.trans_lt ha) hb
    have he : t ∈ Icc 0 T := ⟨ht.1,ha.le⟩
    rw [← hP]
    change 0 ≤ P.D₀ t
    rw [P.d_eq t he]
    exact (norm_nonneg (P.J t 0)).trans (le_ciSup
      (show BddAbove (Set.range fun x => ‖P.J t x‖) from
        ⟨P.M,by rintro _ ⟨x,rfl⟩; exact P.bj t he x⟩) 0)
  obtain ⟨V,hv,Q,hq,hall⟩ := Scaled.continuation I.compact I.smooth
    (U := U) (S := R) (A := ∫ t in Ico 0 U, gradient f t) (by
      intro ε hε
      obtain ⟨T,ha,hb⟩ := exists_between (max_lt hu (sub_lt_self U hε))
      obtain ⟨ht,hn⟩ := max_lt_iff.mp ha
      obtain ⟨P,hP⟩ := getSolution T ht hb
      refine ⟨T,ht.le,hb,hn,P,by rw [hP,h0],by rw [hP]; exact hr T ⟨ht.le,hb⟩,?_⟩
      rw [intervalIntegral.integral_of_le ht.le,show P.D₀ = gradient f by rw [← hP]; rfl]
      exact setIntegral_mono_set hi ((ae_restrict_iff' measurableSet_Ico).mpr
        (Eventually.of_forall pos))
        (show Ioc 0 T ⊆ Ico 0 U from fun _ h => ⟨h.1.le,h.2.trans_lt hb⟩).eventuallySubset)
  refine ⟨V,hv,Q,from_data I Q (hu.trans hv) hq,?_⟩
  intro t ht
  obtain ⟨T,ha,hb⟩ := exists_between ht.2
  obtain ⟨P,hP⟩ := getSolution T (ht.1.trans_lt ha) hb
  exact (hall P hb.le (by rw [hP,h0]) t ⟨ht.1,ha.le⟩).trans (congrFun hP t)

/-- Proposition p:classical, including the field budget on the chosen window. -/
theorem proposition_classical (I : Initial) :
    (∃ T : ℝ, 0 < T ∧ ∃ P : ClassicalDensity T, P.f 0 = I.p ∧ smoothSolution P ∧
      (∀ Q : First T, Q.f 0 = I.p → ∀ t ∈ Icc 0 T, P.f t = Q.f t) ∧
      (∫ t in Icc 0 T, (t+T)*P.D₀ t) ≤ 1/16) ∧ extendible I :=
  ⟨⟨I.time,I.positive,I.solution,I.solution_initial,
    from_data I I.solution I.positive I.solution_initial,
    unique I I.solution I.positive I.solution_initial,I.field_budget⟩,continuation I⟩
end
end NewtonI.VP.Picard.Tower
end
