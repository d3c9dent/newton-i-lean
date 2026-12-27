import NewtonI.VP.Poisson

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
PicardForce, PicardFlow, PicardStep, PicardLimit, PicardMild, PicardUnique, PicardRestart, PicardTransport, PicardClassical. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- PicardForce -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

structure Box (R L T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop extends CompactJet R L T f where
  lip : ∀ t ∈ Icc 0 T, ∀ z w, ‖f t z - f t w‖ ≤ L * ‖z-w‖

variable {R L T : ℝ} {f g : ℝ → PhasePoint → ℝ}
def mass (R : ℝ) := |(∫ z, nearK R z) + ∫ z, farK R z| + 1
theorem mp (R : ℝ) : 0 < mass R := by unfold mass; positivity

theorem estimate {x y : R3} (h : Box R L T f) (k : Box R L T g)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hxy : dist y x ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ z, ‖f t (flipAt x z) - g t (flipAt y z)‖ ≤ b) :
    ‖selfField f t x - selfField g t y‖ ≤ mass R * b := by
  rw [selfField_eq,selfField_eq,convK,convK,← integral_sub (h.toCompactJet.int attractiveK ht x)
    (k.toCompactJet.int attractiveK ht y)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((h.toCompactJet.int attractiveK ht x).sub (k.toCompactJet.int attractiveK ht y)).norm
    (major_int R b x) ?_).trans ?_)
  · intro z
    change ‖f t (flipAt x z) • gravity z.1 - g t (flipAt y z) • gravity z.1‖ ≤ _
    rw [← sub_smul,norm_smul]
    have hd := mul_le_mul_of_nonneg_right (he z) (norm_nonneg (gravity z.1))
    rw [gravity, norm_neg] at hd ⊢
    by_cases hf : f t (flipAt x z) = 0
    · refine major_dom hb hxy z hd ?_
      intro hn
      exact k.supp t ht _ (fun hg => by simp [hf,hg] at hn)
    exact major_dom hb (by simp : dist x x ≤ 1) z hd (fun _ => h.supp t ht _ hf)
  · rw [major_eq,mul_comm b]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hb

theorem force_diff (h : Box R L T f) (k : Box R L T g) {t : ℝ} (ht : t ∈ Icc 0 T)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ z, ‖f t z - g t z‖ ≤ b) (x : R3) :
    ‖selfField f t x - selfField g t x‖ ≤ mass R * b :=
  estimate h k ht (by simp) hb (fun _ => he _)

namespace Box
variable (h : Box R L T f)
include h
theorem field {t : ℝ} (ht : t ∈ Icc 0 T) (x : R3) : ‖selfField f t x‖ ≤ mass R * L := by
  have z : Box R L T (fun _ _ => 0) :=
    ⟨⟨h.pos,continuousOn_const,fun _ _ _ => by simpa using h.pos,fun _ _ _ hn => (hn rfl).elim⟩,
      fun _ _ x y => by simpa using mul_nonneg h.pos (norm_nonneg (x-y))⟩
  simpa [selfField] using force_diff h z ht h.pos (fun w => by simpa using h.bd t ht w) x

theorem spatial {t : ℝ} (ht : t ∈ Icc 0 T) (x y : R3) :
    ‖selfField f t x - selfField f t y‖ ≤ (2*mass R*L) * ‖x-y‖ := by
  have hp := mp R
  have hl := h.pos
  by_cases hd : dist y x ≤ 1
  · refine (estimate h h ht hd (mul_nonneg hl (norm_nonneg (x-y))) ?_).trans (by
      nlinarith [mul_nonneg (mul_nonneg hp.le hl) (norm_nonneg (x-y))])
    intro z
    refine (h.lip t ht _ _).trans_eq ?_
    change L * ‖((x-z.1,z.2) : PhasePoint) - (y-z.1,z.2)‖ = _
    simp [Prod.norm_def,sub_sub_sub_cancel_right]
  have hh : 1 ≤ ‖x-y‖ := by rw [← dist_eq_norm,dist_comm]; exact le_of_not_ge hd
  exact (norm_sub_le ..).trans ((add_le_add (h.field ht x) (h.field ht y)).trans
    ((by ring : mass R*L+mass R*L = 2*mass R*L).le.trans (le_mul_of_one_le_right (by positivity) hh)))

def vector (f : ℝ → PhasePoint → ℝ) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (z.2,selfField f t z.1)
def K (R L : ℝ) := max 1 (2*mass R*L)
omit h in
theorem kp (R L : ℝ) : 0 < K R L := zero_lt_one.trans_le (le_max_left ..)
theorem vlip (t : ℝ) (ht : t ∈ Icc 0 T) (x y : PhasePoint) :
    ‖vector f t x - vector f t y‖ ≤ K R L * ‖x-y‖ :=
  max_le ((show ‖x.2-y.2‖ ≤ ‖x-y‖ from le_max_right ..).trans
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)))
    ((h.spatial ht x.1 y.1).trans (mul_le_mul (le_max_right ..) (le_max_left ..)
      (norm_nonneg _) (kp R L).le))
theorem vc (z : ℝ → PhasePoint) (hz : ContinuousOn z (Icc 0 T)) :
    ContinuousOn (fun t => vector f t (z t)) (Icc 0 T) := by
  unfold vector
  rw [selfField_eq]
  have c := (h.toCompactJet.joint attractiveK).comp
    ((continuousOn_id (s := Icc 0 T)).prodMk hz.fst) (fun _ ht => ⟨ht,trivial⟩)
  simp only [comp_def,uncurry, id_eq] at c
  exact hz.snd.prodMk c
theorem vi (z : ℝ → PhasePoint) (hz : ContinuousOn z (Icc 0 T)) :
    IntegrableOn (fun t => vector f t (z t)) (Icc 0 T) := (h.vc z hz).integrableOn_Icc

def flow {s : ℝ} (hs : s ∈ Icc 0 T) : RoughIntegralFlow 0 T s (vector f) :=
  RoughIntegralFlow.construct hs (kp R L).le _ h.vi h.vlip
end Box
end Picard
end
end NewtonI.VP
end

/- PicardFlow -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T s : ℝ} {f g : ℝ → PhasePoint → ℝ}

theorem small_curve {w F : ℝ → PhasePoint} {A B : ℝ}
    (hs : s ∈ Icc 0 T) (hk : K R L * T ≤ 1/2)
    (hc : ContinuousOn w (Icc 0 T)) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ A + ‖∫ u in s..t, F u‖)
    (hl : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ K R L * ‖w t‖ + B) :
    ∀ t ∈ Icc 0 T, ‖w t‖ ≤ 2*(A+B*T) := by
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩ hc.norm
  have hp := kp R L
  have hi : ‖∫ v in s..u, F v‖ ≤ (K R L * ‖w u‖ + B)*T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K R L * ‖w u‖ + B) ?_).trans
      (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hu.1,hs.2],by linarith [hs.1,hu.2]⟩) (by positivity))
    intro v hv
    have hv' := uIcc_subset_Icc hs hu (uIoc_subset_uIcc hv)
    exact (hl v hv').trans (add_le_add_left (mul_le_mul_of_nonneg_left (hmax hv') hp.le) _)
  intro t ht
  exact (show ‖w t‖ ≤ ‖w u‖ from hmax ht).trans (by
    nlinarith only [he u hu,hi,mul_le_mul_of_nonneg_right hk (norm_nonneg (w u))])

namespace Box
variable (h : Box R L T f)
include h
theorem compare (k : Box R L T g) (hs : s ∈ Icc 0 T) (hk : K R L * T ≤ 1/2)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ t ∈ Icc 0 T, ∀ z, ‖f t z - g t z‖ ≤ b)
    (x y : PhasePoint) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(h.flow hs).atPhase x t - (k.flow hs).atPhase y t‖ ≤ 2*(‖x-y‖+mass R*b*T) := by
  let u := (h.flow hs).atPhase x
  let v := (k.flow hs).atPhase y
  have hu : ContinuousOn u (Icc 0 T) := (h.flow hs).continuousOn x
  have hv : ContinuousOn v (Icc 0 T) := (k.flow hs).continuousOn y
  refine small_curve (F := fun r => vector f r (u r) - vector g r (v r)) hs hk
    (hu.sub hv) (norm_nonneg (x-y)) (mul_nonneg (mp R).le hb) ?_ ?_ t ht
  · intro r hr
    have sub := uIcc_subset_Icc hs hr
    rw [intervalIntegral.integral_sub ((h.vi u hu).mono_set sub).intervalIntegrable
      ((k.vi v hv).mono_set sub).intervalIntegrable]
    change ‖(h.flow hs).atPhase x r - (k.flow hs).atPhase y r‖ ≤ _
    rw [(h.flow hs).equation x r hr,(k.flow hs).equation y r hr,add_sub_add_comm]
    exact norm_add_le .. 
  · intro r hr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (vector f r (v r)) _).trans
      (add_le_add (h.vlip r hr _ _) ?_)
    exact max_le (by simp [vector]; exact mul_nonneg (mp R).le hb)
      (force_diff h k hr hb (he r hr) (v r).1)

theorem grow (hs : s ∈ Icc 0 T) (hk : K R L * T ≤ 1/2)
    (x : PhasePoint) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖(h.flow hs).atPhase x t‖ ≤ 2*(‖x‖+mass R*L*T) := by
  let u := (h.flow hs).atPhase x
  refine small_curve (F := fun r => vector f r (u r)) hs hk ((h.flow hs).continuousOn x)
    (norm_nonneg x) (mul_nonneg (mp R).le h.pos) ?_ ?_ t ht
  · intro r hr
    rw [(h.flow hs).equation x r hr]
    exact norm_add_le ..
  · intro r hr
    exact max_le ((show ‖(u r).2‖ ≤ ‖u r‖ from le_max_right ..).trans
      ((le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)).trans
        (le_add_of_nonneg_right (mul_nonneg (mp R).le h.pos))))
      ((h.field hr _).trans (le_add_of_nonneg_left (mul_nonneg (kp R L).le (norm_nonneg _))))
def back (s : ℝ) (z : PhasePoint) :=
  if hs : s ∈ Icc 0 T then (h.flow hs).atPhase z 0 else z

theorem back_eq (hs : s ∈ Icc 0 T) (z : PhasePoint) :
    h.back s z = (h.flow hs).atPhase z 0 := dif_pos hs

theorem back_cont (hk : K R L * T ≤ 1/2) :
    ContinuousOn (uncurry h.back) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hp.1.1.trans hp.1.2⟩
  let u := (h.flow hp.1).atPhase p.2
  have hc : ContinuousOn u (Icc 0 T) := (h.flow hp.1).continuousOn _
  have c : ContinuousOn (fun q : ℝ × PhasePoint => 2*‖q.2-u q.1‖) (Icc 0 T ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_snd.sub (hc.comp (continuousOn_fst (s := Icc 0 T ×ˢ (univ : Set PhasePoint))) (fun _ he => he.1))).norm
  have e : 2*‖p.2-u p.1‖ = 0 := by simp [u,(h.flow hp.1).initial hp.1]
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hd,hd'⟩ := Metric.continuousWithinAt_iff.mp (c p hp) ε hε
  refine ⟨δ,hd,?_⟩
  intro q hq hdist
  have hh := hd' hq hdist
  rw [e,dist_zero_right,Real.norm_of_nonneg (by positivity)] at hh
  have hr : (h.flow hq.1).atPhase (u q.1) 0 = u 0 :=
    (h.flow hp.1).restart (h.flow hq.1) hp.1 hq.1 (kp R L).le h.vi h.vlip p.2 h0
  have hb := h.compare h hq.1 hk (le_refl (0:ℝ)) (by intros; simp) q.2 (u q.1) 0 h0
  rw [hr,mul_zero,zero_mul,add_zero] at hb
  rw [dist_eq_norm]
  change ‖h.back q.1 q.2 - h.back p.1 p.2‖ < ε
  rw [h.back_eq hp.1,h.back_eq hq.1]
  exact lt_of_le_of_lt hb hh
end Box
end Picard
end
end NewtonI.VP
end

/- PicardStep -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {f g : ℝ → PhasePoint → ℝ} {p : PhasePoint → ℝ}
structure Seed (p : PhasePoint → ℝ) (R L : ℝ) : Prop where
  r : 4 ≤ R
  l : 1 ≤ L
  cont : Continuous p
  bd : ∀ z, ‖p z‖ ≤ L
  supp : ∀ z, p z ≠ 0 → ‖z‖ ≤ R/4
  lip : ∀ z w, ‖p z - p w‖ ≤ L/2 * ‖z-w‖

theorem compact_bound {E : Type} [NormedAddCommGroup E] {u : PhasePoint → E}
    (h : HasCompactSupport u) (c : Continuous u) : ∃ C : ℝ, ∀ z, ‖u z‖ ≤ C := by
  obtain ⟨C,hc⟩ := (show IsCompact (tsupport u) from h).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0,fun z => ?_⟩
  by_cases hz : u z = 0
  · rw [hz,norm_zero]; exact le_max_right ..
  exact (hc _ (subset_closure (show z ∈ support u from hz))).trans (le_max_left ..)

theorem seed_of_smooth (hs : HasCompactSupport p) (hc : ContDiff ℝ 1 p) :
    ∃ R L, Seed p R L := by
  obtain ⟨A,hA⟩ := (show IsCompact (tsupport p) from hs).exists_bound_of_continuousOn
    (continuousOn_id (s := tsupport p))
  obtain ⟨B,hB⟩ := compact_bound hs hc.continuous
  obtain ⟨D,hD⟩ := compact_bound (hs.fderiv ℝ) (hc.continuous_fderiv (by decide))
  refine ⟨4*(max A 1),max 1 (max B (2*D)),⟨by linarith [le_max_right A 1],le_max_left ..,
    hc.continuous,fun z => (hB z).trans (le_max_of_le_right (le_max_left ..)),?_,?_⟩⟩
  · intro z hz
    have hh : ‖z‖ ≤ A := hA z (subset_closure (show z ∈ support p from hz))
    linarith [le_max_left A 1]
  · intro z w
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ => (hc.differentiable (by decide) y).hasFDerivAt.hasFDerivWithinAt)
      (fun y _ => (hD y).trans (by linarith [le_max_right B (2*D),le_max_right (1:ℝ) (max B (2*D))]))
      convex_univ (mem_univ w) (mem_univ z)

def update (p : PhasePoint → ℝ) (h : Box R L T f) (t : ℝ) (z : PhasePoint) := p (h.back t z)

namespace Seed
variable (a : Seed p R L)
include a
theorem init (T : ℝ) : Box R L T (fun _ => p) := by
  have hl := a.l
  refine ⟨⟨by linarith,(a.cont.comp continuous_snd).continuousOn,fun _ _ => a.bd,
    fun t ht z hz => (a.supp z hz).trans (by linarith [a.r])⟩,?_⟩
  exact fun _ _ x y => (a.lip x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem step (hk : K R L*T ≤ 1/2) (h : Box R L T f) : Box R L T (update p h) := by
  refine ⟨⟨h.pos,a.cont.comp_continuousOn (h.back_cont hk),fun _ _ _ => a.bd _,?_⟩,?_⟩
  · intro t ht z hz
    have ht0 := ht.1.trans ht.2
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht0⟩
    have hb := a.supp (h.back t z) hz
    rw [h.back_eq ht] at hb
    have hg := h.grow h0 hk ((h.flow ht).atPhase z 0) t ht
    rw [(h.flow ht).restart (h.flow h0) ht h0 (kp R L).le h.vi h.vlip z ht,
      (h.flow ht).initial ht] at hg
    have hh : 2*mass R*L*T ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (le_max_right ..) ht0).trans hk
    linarith [a.r]
  · intro t ht z w
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.1.trans ht.2⟩
    have hh := h.compare h ht hk (le_refl (0:ℝ)) (by intros; simp) z w 0 h0
    simp only [mul_zero,zero_mul,add_zero] at hh
    unfold update
    rw [h.back_eq ht,h.back_eq ht]
    exact (a.lip _ _).trans ((mul_le_mul_of_nonneg_left hh (half_pos (zero_lt_one.trans_le a.l)).le).trans_eq (by ring))

theorem contract (hk : K R L*T ≤ 1/2) (h : Box R L T f) (k : Box R L T g)
    {b : ℝ} (hb : 0 ≤ b) (he : ∀ t ∈ Icc 0 T, ∀ z, ‖f t z - g t z‖ ≤ b)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ‖update p h t z - update p k t z‖ ≤ b/2 := by
  have ht0 := ht.1.trans ht.2
  have hh := h.compare k ht hk hb he z z 0 ⟨le_rfl,ht0⟩
  rw [sub_self,norm_zero,zero_add] at hh
  unfold update
  rw [h.back_eq ht,k.back_eq ht]
  refine (a.lip _ _).trans ((mul_le_mul_of_nonneg_left hh (div_nonneg h.pos (by norm_num))).trans ?_)
  have hi : 2*mass R*L*T ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) ht0).trans hk
  nlinarith only [mul_le_mul_of_nonneg_right hi hb,hb]
end Seed
end Picard
end
end NewtonI.VP
end

/- PicardLimit -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ}
def err (L : ℝ) (n : ℕ) := 2*L * (1/2:ℝ)^n

theorem vanishes (L : ℝ) : Tendsto (err L) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 2*L * (1/2:ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (2*L)

theorem en (hl : 0 ≤ L) (n : ℕ) : 0 ≤ err L n := by unfold err; positivity

namespace Seed
variable (a : Seed p R L) (hk : K R L*T ≤ 1/2)
def seq : ℕ → {f // Box R L T f}
  | 0 => ⟨fun _ => p,a.init T⟩
  | n+1 => let F := seq n
           ⟨update p F.property,a.step hk F.property⟩

include a hk
theorem rate (n m : ℕ) (hn : n ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    ‖(a.seq hk n).val t z - (a.seq hk m).val t z‖ ≤ err L n := by
  induction n generalizing m t z with
  | zero =>
    refine (norm_sub_le ..).trans ((add_le_add ((a.seq hk 0).property.bd _ ht z)
      ((a.seq hk m).property.bd _ ht z)).trans_eq ?_)
    simp [err,two_mul]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have h := a.contract hk (a.seq hk n).property (a.seq hk m).property
        (en (zero_le_one.trans a.l) n) (ih m (by omega)) t ht z
      exact h.trans_eq (by unfold err; rw [pow_succ];ring)

theorem limit_exists :
    ∃ f : ℝ → PhasePoint → ℝ, ∃ h : Box R L T f,
      (∀ t ∈ Icc 0 T, ∀ z, f t z = update p h t z) ∧
      ∀ n t, t ∈ Icc 0 T → ∀ z, ‖(a.seq hk n).val t z - f t z‖ ≤ err L n := by
  let u := fun n => (a.seq hk n).val
  let f := fun t z => limUnder atTop (fun n => u n t z)
  have hl : 0 ≤ L := zero_le_one.trans a.l
  have htend (t) (ht : t ∈ Icc 0 T) (z) :
      Tendsto (fun n => u n t z) atTop (𝓝 (f t z)) := by
    have hc : CauchySeq (fun n => u n t z) := cauchySeq_of_le_tendsto_0' (err L)
      (fun n m hnm => by rw [dist_eq_norm]; exact a.rate hk n m hnm t ht z) (vanishes L)
    exact hc.tendsto_limUnder
  have hr (n : ℕ) (t) (ht : t ∈ Icc 0 T) (z) : ‖u n t z - f t z‖ ≤ err L n := by
    apply le_of_tendsto (tendsto_const_nhds.sub (htend t ht z)).norm
    filter_upwards [eventually_ge_atTop n] with m hm using a.rate hk n m hm t ht z
  have hu : TendstoUniformlyOn (fun n => uncurry (u n)) (uncurry f) atTop (Icc 0 T ×ˢ univ) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [(vanishes L).eventually (gt_mem_nhds he)] with n hn
    intro x hx
    rw [dist_comm,dist_eq_norm]
    exact (hr n x.1 hx.1 x.2).trans_lt hn
  have H : Box R L T f := by
    refine ⟨⟨hl,hu.continuousOn (Eventually.frequently (Eventually.of_forall
      fun n => (a.seq hk n).property.cont)),?_,?_⟩,?_⟩
    · intro t ht z
      exact le_of_tendsto (htend t ht z).norm (Eventually.of_forall fun n =>
        (a.seq hk n).property.bd t ht z)
    · intro t ht z hz
      by_contra hn
      apply hz
      exact tendsto_nhds_unique (htend t ht z)
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
          (not_ne_iff.mp (fun ne => hn ((a.seq hk n).property.supp t ht z ne))).symm))
    · intro t ht z w
      exact le_of_tendsto ((htend t ht z).sub (htend t ht w)).norm
        (Eventually.of_forall fun n => (a.seq hk n).property.lip t ht z w)
  refine ⟨f,H,?_,hr⟩
  intro t ht z
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hh := ((htend t ht z).comp (tendsto_add_atTop_nat 1)).sub
    (tendsto_const_nhds (x := update p H t z))
  apply le_of_tendsto_of_tendsto hh.norm (vanishes L)
  exact Eventually.of_forall fun n =>
    (a.contract hk (a.seq hk n).property H (en hl n) (hr n) t ht z).trans
      (half_le_self (en hl n))
end Seed
end Picard
end
end NewtonI.VP
end

/- PicardMild -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ} {f g : ℝ → PhasePoint → ℝ}
structure Mild (p : PhasePoint → ℝ) (R L T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop
    extends Box R L T f where
  fixed : ∀ t ∈ Icc 0 T, ∀ z, f t z = update p toBox t z

theorem Mild.initial (h : Mild p R L T f) (ht : 0 ≤ T) : f 0 = p := by
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
  funext z
  rw [h.fixed 0 hz,update,h.toBox.back_eq hz,(h.toBox.flow hz).initial hz]

theorem Mild.unique (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    (h : Mild p R L T f) (k : Mild p R L T g) :
    ∀ t ∈ Icc 0 T, f t = g t := by
  have e (n : ℕ) : ∀ t ∈ Icc 0 T, ∀ z, ‖f t z-g t z‖ ≤ err L n := by
    induction n with
    | zero =>
      intro t ht z
      exact (norm_sub_le ..).trans ((add_le_add (h.bd t ht z) (k.bd t ht z)).trans_eq
        (by simp [err,two_mul]))
    | succ n ih =>
      intro t ht z
      rw [h.fixed t ht,k.fixed t ht]
      exact (a.contract hk h.toBox k.toBox (en h.pos n) ih t ht z).trans_eq
        (by unfold err; rw [pow_succ]; ring)
  intro t ht
  funext z
  apply sub_eq_zero.mp
  exact norm_le_zero_iff.mp (ge_of_tendsto (vanishes L) (Eventually.of_forall fun n => e n t ht z))

theorem local_picard (hp : HasCompactSupport p) (hc : ContDiff ℝ 1 p)
    (hn : ∀ z, 0 ≤ p z) (hp0 : IsProbabilityMeasure (phaseDensity p)) :
    ∃ R L T, 0 < T ∧ T ≤ 1 ∧ ∃ a : Seed p R L, ∃ hk : K R L*T ≤ 1/2,
      ∃ f : ℝ → PhasePoint → ℝ, Mild p R L T f ∧ f 0 = p ∧
        IsProbabilityMeasure (phaseDensity (f 0)) ∧
        (∀ t ∈ Icc 0 T, ∀ z, 0 ≤ f t z) ∧
        (∀ n t, t ∈ Icc 0 T → ∀ z, ‖(a.seq hk n).val t z - f t z‖ ≤ err L n) ∧
        ∀ g, Mild p R L T g → ∀ t ∈ Icc 0 T, f t = g t := by
  obtain ⟨R,L,a⟩ := seed_of_smooth hp hc
  let T := min 1 ((1/2)/K R L)
  have h := kp R L
  have ht : 0 < T := by unfold T; positivity
  have hk : K R L*T ≤ 1/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ h).mp (min_le_right ..)
  obtain ⟨f,b,e,r⟩ := a.limit_exists hk
  have H : Mild p R L T f := ⟨b,e⟩
  refine ⟨R,L,T,ht,min_le_left ..,a,hk,f,H,H.initial ht.le,by rwa [H.initial ht.le],?_,r,
    fun _ k => Mild.unique a hk H k⟩
  intro t h' z
  rw [e _ h']
  exact hn _
end Picard
end
end NewtonI.VP
end

/- PicardUnique -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T s d : ℝ} {f : ℝ → PhasePoint → ℝ}

theorem path_deriv (h : Box R L T f) (hs : s ∈ Icc 0 T) (z : PhasePoint)
    {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt ((h.flow hs).atPhase z) (vector f r ((h.flow hs).atPhase z r)) r := by
  have hJ : Icc 0 T ∈ 𝓝 r := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
  have hc := h.vc _ ((h.flow hs).continuousOn z)
  have hi := hc.integrableOn_Icc (μ := volume)
  have hm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hi.aestronglyMeasurable hJ
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hi.mono_set (uIcc_subset_Icc hs (Ioo_subset_Icc_self hr))).intervalIntegrable hm
    (hc.continuousAt hJ)).const_add z
  exact hd.congr_of_eventuallyEq (by filter_upwards [hJ] with u hu using (h.flow hs).equation z u hu)

variable (P : ClassicalDensity T)
def shift (s : ℝ) (r : ℝ) := P.f (s+r)
theorem shifted (hs : 0 ≤ s) (hd : s+d ≤ T) (hr : P.c₀ ≤ R) (hl : P.cf ≤ L) :
    Mild (P.f s) R L d (shift P s) := by
  have sub (t) (ht : t ∈ Icc 0 d) : s+t ∈ Icc 0 T :=
    ⟨add_nonneg hs ht.1,(add_le_add_right ht.2 s).trans hd⟩
  have B : Box R L d (shift P s) := by
    refine ⟨⟨P.hcf.le.trans hl,?_,fun t ht z => (P.jet.bd _ (sub t ht) z).trans hl,
      fun t ht z hz => (P.jet.supp _ (sub t ht) z hz).trans hr⟩,?_⟩
    · exact P.fc.comp (f := fun q : ℝ × PhasePoint => (s+q.1,q.2))
        (by fun_prop) (fun q hq => ⟨sub _ hq.1,trivial⟩)
    · intro t ht z w
      exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun y _ => (P.phaseDeriv _ (sub t ht) y).hasFDerivWithinAt)
        (fun y _ => (P.derivBound _ (sub t ht) y).trans hl) convex_univ (mem_univ w) (mem_univ z)
  refine ⟨B,?_⟩
  intro t ht z
  unfold update
  rw [B.back_eq ht]
  let u := (B.flow ht).atPhase z
  have he : u t = z := (B.flow ht).initial ht _
  rcases ht.1.eq_or_lt with h0|h0
  · change P.f (s+t) z = P.f s (u 0)
    rw [h0,he,← h0,add_zero]
  let g := fun r => P.f (s+r) (u r)
  have hu : ContinuousOn u (Icc 0 t) := ((B.flow ht).continuousOn z).mono (Icc_subset_Icc_right ht.2)
  have hc : ContinuousOn g (Icc 0 t) := P.fc.comp
    ((continuousOn_const.add continuousOn_id).prodMk hu)
    (fun _ h => ⟨sub _ (Icc_subset_Icc_right ht.2 h),trivial⟩)
  have hv (r : ℝ) (h : r ∈ Ioo 0 t) : HasDerivAt g 0 r := by
    have ha : s+r ∈ Ioo 0 T := ⟨by linarith [h.1],by linarith [h.2,ht.2]⟩
    have hh := ((hasDerivAt_id' r).const_add s).prodMk
      (path_deriv B ht z (show r ∈ Ioo 0 d from ⟨h.1,h.2.trans_le ht.2⟩))
    rw [← P.vlasov _ ha (u r)]
    exact (P.derivative _ ha _).comp_hasDerivAt r hh
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) h0 hc hv
  have hh := sub_eq_zero.mp ((div_eq_zero_iff.mp e.symm).resolve_right (sub_pos.mpr h0).ne')
  unfold g at hh
  rw [he,add_zero] at hh
  exact hh

theorem classical_unique (Q : ClassicalDensity T) (h0 : P.f 0 = Q.f 0) :
    ∀ t ∈ Icc 0 T, P.f t = Q.f t := by
  let R := 4 * max 1 (max P.c₀ Q.c₀)
  let L := 2 * max 1 (max P.cf Q.cf)
  have r : 4 ≤ R := by unfold R; linarith [le_max_left (1:ℝ) (max P.c₀ Q.c₀)]
  have l : 1 ≤ L := by unfold L; linarith [le_max_left (1:ℝ) (max P.cf Q.cf)]
  have rp : P.c₀ ≤ R/4 := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_left P.c₀ Q.c₀]
  have rq : Q.c₀ ≤ R := by unfold R; linarith [le_max_right (1:ℝ) (max P.c₀ Q.c₀),le_max_right P.c₀ Q.c₀,Q.hc₀]
  have lp : P.cf ≤ L/2 := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_left P.cf Q.cf]
  have lq : Q.cf ≤ L := by unfold L; linarith [le_max_right (1:ℝ) (max P.cf Q.cf),le_max_right P.cf Q.cf,Q.hcf]
  let δ := (1/2)/K R L
  have hp := kp R L
  have hδ : 0 < δ := by unfold δ; positivity
  have step (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ n*δ → P.f t = Q.f t := by
    induction n with
    | zero =>
      intro t ht h
      rw [show t = 0 by simpa using le_antisymm (by simpa using h : t ≤ 0) ht.1]
      exact h0
    | succ n ih =>
      intro t ht h
      rw [Nat.cast_succ] at h
      by_cases he : t ≤ n*δ
      · exact ih _ ht he
      let s := (n:ℝ)*δ
      have hs : s ∈ Icc 0 T := ⟨by unfold s; positivity,(le_of_not_ge he).trans ht.2⟩
      have eq := ih s hs le_rfl
      have a : Seed (P.f s) R L := by
        refine ⟨r,l,P.jet.slice hs,fun z => (P.jet.bd s hs z).trans (by linarith),
          fun z hz => (P.jet.supp s hs z hz).trans rp,?_⟩
        intro z w
        exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ => (P.phaseDeriv s hs y).hasFDerivWithinAt)
          (fun y _ => (P.derivBound s hs y).trans lp) convex_univ (mem_univ w) (mem_univ z)
      have st : s+(t-s) ≤ T := by linarith [ht.2]
      have b := shifted Q hs.1 st rq lq
      rw [← eq] at b
      have hk : K R L*(t-s) ≤ 1/2 := by
        rw [mul_comm,← le_div_iff₀ hp]
        change t-s ≤ δ
        unfold s
        linarith
      have hh := Mild.unique a hk (shifted P hs.1 st (by linarith) (by linarith)) b
        (t-s) ⟨sub_nonneg.mpr (le_of_not_ge he),le_rfl⟩
      simpa [shift] using hh
  intro t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t/δ)
  exact step n t ht ((div_lt_iff₀ hδ).mp hn).le
end Picard
end
end NewtonI.VP
end

/- PicardRestart -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {T : ℝ}

theorem reverse_bound {A : ℝ} (ht : 0 ≤ T) (ha : 0 ≤ A) {w b : ℝ → ℝ}
    (hi : IntervalIntegrable w volume 0 T) (hn : ∀ t ∈ Icc 0 T, 0 ≤ w t)
    (hc : ContinuousOn b (Icc 0 T))
    (he : ∀ t ∈ Icc 0 T, b t ≤ A + ∫ s in t..T, w s*b s) :
    b 0 ≤ A * Real.exp (∫ s in (0:ℝ)..T, w s) := by
  let r := fun t => T-t
  have hr : MapsTo r (Icc 0 T) (Icc 0 T) :=
    fun t h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hc' : ContinuousOn (b ∘ r) (Icc 0 T) := hc.comp
    (continuous_const.sub continuous_id).continuousOn hr
  have hi' : IntervalIntegrable (w ∘ r) volume 0 T := by
    simpa [r,comp_def] using hi.symm.comp_sub_left T
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  have hg := integral_gronwall ht ha hi' (fun t h => hn _ (hr h))
    (φ := b ∘ r) ⟨max M 0,le_max_right ..,fun t h => (le_abs_self _).trans
      ((hm t h).trans (le_max_left ..))⟩
    (hi'.mul_continuousOn (by rw [uIcc_of_le ht]; exact hc')) ?_ T ⟨ht,le_rfl⟩
  · simpa only [r,comp_apply,sub_self,intervalIntegral.integral_comp_sub_left,sub_zero] using hg
  · intro t h
    change b (T-t) ≤ A + ∫ u in (0:ℝ)..t, (fun v => w v*b v) (T-u)
    rw [intervalIntegral.integral_comp_sub_left (fun v => w v*b v),sub_zero]
    exact he _ (hr h)

variable (P : ClassicalDensity T)
theorem weighted_lip (t : ℝ) (ht : t ∈ Icc 0 T) (z w : PhasePoint) :
    ‖vector P.f t z - vector P.f t w‖ ≤ (1+P.D₀ t)*‖z-w‖ := by
  have hn := (norm_nonneg _).trans (P.bd t ht 0)
  have h : ‖selfField P.f t z.1-selfField P.f t w.1‖ ≤ P.D₀ t * ‖z.1-w.1‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (P.de t ht x).hasFDerivWithinAt) (fun x _ => P.bd t ht x)
      convex_univ (mem_univ _) (mem_univ _)
  exact max_le ((show ‖z.2-w.2‖ ≤ ‖z-w‖ from le_max_right ..).trans
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hn)))
    (h.trans (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_max_left ..) (norm_nonneg _) (by positivity)))

theorem gradient_control (ht : 0 ≤ T) {C : ℝ} (hc : 0 ≤ C)
    (hinit : ∀ z w, ‖P.f 0 z-P.f 0 w‖ ≤ C * ‖z-w‖) (z w : PhasePoint) :
    ‖P.f T z-P.f T w‖ ≤ (C * Real.exp (T + ∫ t in (0:ℝ)..T, P.D₀ t))*‖z-w‖ := by
  have H : Mild (P.f 0) P.c₀ P.cf T P.f := by
    simpa only [show shift P 0 = P.f by funext t; simp [shift] ] using shifted P (s := 0) (d := T) le_rfl (by simp) le_rfl le_rfl
  have he : T ∈ Icc 0 T := ⟨ht,le_rfl⟩
  let U := H.toBox.flow he
  let x := U.atPhase z
  let y := U.atPhase w
  have hx : ContinuousOn x (Icc 0 T) := U.continuousOn z
  have hy : ContinuousOn y (Icc 0 T) := U.continuousOn w
  have hi : IntervalIntegrable P.D₀ volume 0 T := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact ((sup_integrable ht P.cj P.bj).congr_fun
      (fun t h => (P.d_eq t h).symm) measurableSet_Icc)
  have hw : IntervalIntegrable (fun t => 1 + P.D₀ t) volume 0 T :=
    intervalIntegrable_const.add hi
  have hxy := (hx.sub hy).norm
  have hh := reverse_bound ht (norm_nonneg (z-w)) hw
    (fun t h => add_nonneg zero_le_one ((norm_nonneg _).trans (P.bd t h 0))) hxy ?_
  · rw [H.fixed T he z,H.fixed T he w,update,update,H.toBox.back_eq he,H.toBox.back_eq he]
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one] at hh
    exact (hinit (x 0) (y 0)).trans ((mul_le_mul_of_nonneg_left hh hc).trans_eq (by ring))
  · intro t h
    have sub := uIcc_subset_Icc he h
    have ix := ((H.toBox.vi x hx).mono_set sub).intervalIntegrable (a := T) (b := t)
    have iy := ((H.toBox.vi y hy).mono_set sub).intervalIntegrable (a := T) (b := t)
    change ‖U.atPhase z t-U.atPhase w t‖ ≤ _
    rw [U.equation z t h,U.equation w t h,add_sub_add_comm,← intervalIntegral.integral_sub ix iy]
    refine (norm_add_le ..).trans (add_le_add_right ?_ _)
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    rw [uIoc_of_ge h.2,intervalIntegral.integral_of_le h.2]
    have im := hw.mul_continuousOn (by rw [uIcc_of_le ht]; exact hxy)
    refine setIntegral_mono_on (by simpa [uIoc_of_ge h.2] using (ix.sub iy).norm.def')
      (im.def'.mono_set (by rw [uIoc_of_le ht]; exact Ioc_subset_Ioc_left h.1))
      measurableSet_Ioc (fun r hr => weighted_lip P r ⟨h.1.trans hr.1.le,hr.2⟩ _ _)
end Picard
end
end NewtonI.VP
end

/- PicardTransport -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box Asymptotics
variable {R L T : ℝ} {p : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}

theorem Mild.along (h : Mild p R L T f) {t : ℝ} (ht : t ∈ Icc 0 T)
    (z : PhasePoint) (s : ℝ) (hs : s ∈ Icc 0 T) :
    f s ((h.toBox.flow ht).atPhase z s) = f t z := by
  rw [h.fixed s hs,h.fixed t ht,update,update,h.toBox.back_eq hs,h.toBox.back_eq ht,
    (h.toBox.flow ht).restart (h.toBox.flow hs) ht hs (kp R L).le h.toBox.vi h.toBox.vlip z
      (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,ht.1.trans ht.2⟩)]

def transverse (v : PhasePoint) : (ℝ × PhasePoint) →L[ℝ] PhasePoint :=
  ContinuousLinearMap.snd ℝ ℝ PhasePoint -
    (ContinuousLinearMap.fst ℝ ℝ PhasePoint).smulRight v

theorem Mild.total (h : Mild p R L T f) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {d : ℝ → PhasePoint → PhasePoint →L[ℝ] ℝ}
    (hd : ∀ r ∈ Icc 0 T, ∀ x, HasFDerivAt (f r) (d r x) x)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ)) (z : PhasePoint) :
    HasFDerivAt (uncurry f) ((d t z).comp (transverse (vector f t z))) (t,z) := by
  have hi := Ioo_subset_Icc_self ht
  let u := (h.toBox.flow hi).atPhase z
  have hu : u t = z := (h.toBox.flow hi).initial hi z
  have hv : HasDerivAt u (vector f t z) t := by
    have hv' : HasDerivAt u (vector f t (u t)) t := path_deriv h.toBox hi z ht
    rwa [hu] at hv'
  let A := fun q : ℝ × PhasePoint => q.2 - u q.1
  have ha : HasFDerivAt A (transverse (vector f t z)) (t,z) := by
    have hf := (ContinuousLinearMap.fst ℝ ℝ PhasePoint).hasFDerivAt (x := (t,z))
    have e := (ContinuousLinearMap.snd ℝ ℝ PhasePoint).hasFDerivAt (x := (t,z)) |>.sub
      (hv.hasFDerivAt.comp (t,z) hf)
    convert e using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro q
      simp [transverse]
  have az : A (t,z) = 0 := by simp [A,hu]
  have ho : A =O[𝓝 (t,z)] (fun q => q-(t,z)) := by
    simpa [az] using ha.isBigO_sub
  have hr : (fun q : ℝ × PhasePoint => f q.1 q.2 - f t z - d t z (A q)) =o[𝓝 (t,z)] A := by
    apply isLittleO_iff.mpr
    intro ε he
    have ht' : Icc 0 T ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])
    have hj : ContinuousAt (uncurry d) (t,z) :=
      hc.continuousAt (prod_mem_nhds ht' univ_mem)
    obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hj ε he
    have hc' : ContinuousAt (fun q : ℝ × PhasePoint => u q.1) (t,z) :=
      hv.continuousAt.comp continuousAt_fst
    have he' : ∀ᶠ q : ℝ × PhasePoint in 𝓝 (t,z), u q.1 ∈ ball z δ :=
      hc'.eventually (by change ball z δ ∈ 𝓝 (u t); rw [hu]; exact ball_mem_nhds _ hδ)
    filter_upwards [he',ball_mem_nhds (t,z) hδ,continuousAt_fst.preimage_mem_nhds ht'] with q hu' hq hq'
    change q.1 ∈ Icc 0 T at hq'
    have hdist := mem_ball.mp hq
    rw [Prod.dist_eq,max_lt_iff] at hdist
    change ‖f q.1 q.2 - f t z - d t z (q.2-u q.1)‖ ≤ _
    rw [← h.along hi z q.1 hq']
    apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun y _ => (hd q.1 hq' y).hasFDerivWithinAt) _ (convex_ball z δ) hu' (mem_ball.mpr hdist.2)
    intro y hy
    have e := hδ' (x := (q.1,y)) (by rw [Prod.dist_eq]; exact max_lt hdist.1 (mem_ball.mp hy))
    rw [dist_eq_norm] at e
    exact e.le
  have hg := hasFDerivAt_iff_isLittleO.mp ((d t z).hasFDerivAt.comp (t,z) ha)
  apply hasFDerivAt_iff_isLittleO.mpr
  refine ((hr.trans_isBigO ho).add hg).congr_left ?_
  intro q
  simp only [comp_apply,az,map_zero,sub_zero,uncurry]
  abel
end Picard
end
end NewtonI.VP
end

/- PicardClassical -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology
namespace NewtonI.VP
noncomputable section
set_option maxHeartbeats 1200000
namespace Picard
open scoped Interval

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ} {f : ℝ → PhasePoint → ℝ}

theorem derivative_box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → PhasePoint → E} {d : ℝ → PhasePoint → PhasePoint →L[ℝ] E}
    (h : CompactJet R L T g) (hd : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (g t) (d t z) z)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ)) : ∃ M, CompactJet R M T d := by
  obtain ⟨C,hc'⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:PhasePoint) R)).exists_bound_of_continuousOn
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  have supp (t) (ht : t ∈ Icc 0 T) (z) (hz : d t z ≠ 0) : ‖z‖ ≤ R := by
    by_contra! hn
    have he : g t =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hn)] with y hy
      exact by_contra fun ne => (not_le.mpr hy) (h.supp t ht y ne)
    exact hz ((hd t ht z).unique ((hasFDerivAt_const (𝕜 := ℝ) (0:E) z).congr_of_eventuallyEq he))
  refine ⟨max C 0,le_max_right ..,hc,?_,supp⟩
  intro t ht z
  by_cases hz : d t z = 0
  · rw [hz,norm_zero]; exact le_max_right ..
  exact (hc' (t,z) ⟨ht,mem_closedBall_zero_iff.mpr (supp t ht z hz)⟩).trans (le_max_left ..)

structure PhaseRegular (T : ℝ) (f : ℝ → PhasePoint → ℝ) : Prop where
  diff : ∀ t ∈ Icc 0 T, ∀ z, DifferentiableAt ℝ (f t) z
  cont : ContinuousOn (fun q : ℝ × PhasePoint => fderiv ℝ (f q.1) q.2) (Icc 0 T ×ˢ univ)
  diff2 : ∀ t ∈ Icc 0 T, ∀ z, DifferentiableAt ℝ (fderiv ℝ (f t)) z
  cont2 : ContinuousOn (fun q : ℝ × PhasePoint => fderiv ℝ (fderiv ℝ (f q.1)) q.2) (Icc 0 T ×ˢ univ)

theorem Mild.classical (H : Mild p R L T f) (ht : 0 < T)
    (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p))
    (hr : PhaseRegular T f) : ∃ P : ClassicalDensity T, P.f = f := by
  let d := fun t => fderiv ℝ (f t)
  let dd := fun t => fderiv ℝ (d t)
  have hd (t) (h : t ∈ Icc 0 T) (z) : HasFDerivAt (f t) (d t z) z :=
    (hr.diff t h z).hasFDerivAt
  have hdd (t) (h : t ∈ Icc 0 T) (z) : HasFDerivAt (d t) (dd t z) z :=
    (hr.diff2 t h z).hasFDerivAt
  obtain ⟨A,hA⟩ := derivative_box H.toCompactJet hd hr.cont
  obtain ⟨B,hB⟩ := derivative_box hA hdd hr.cont2
  refine ⟨{
    f := f
    c₀ := max 1 (2*R)
    cf := max 1 (max L (max A B))
    hc₀ := le_max_left ..
    hcf := zero_lt_one.trans_le (le_max_left ..)
    fc := H.cont
    df := fun t z => (d t z).comp (transverse (vector f t z))
    derivative := fun t h => H.total h hd hr.cont
    vlasov := ?_
    phaseD := d
    phaseDeriv := hd
    derivBound := fun t h z => (hA.bd t h z).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_left ..)))
    nonneg := ?_
    bounded := fun t h z => (le_abs_self _).trans ((H.bd t h z).trans
      (le_max_of_le_right (le_max_left ..)))
    support := ?_
    prob := by rwa [H.initial ht.le]
    phaseC := hr.cont
    phaseDD := dd
    phaseDeriv2 := hdd
    phaseC2 := hr.cont2
    derivBound2 := fun t h z => (hB.bd t h z).trans
      (le_max_of_le_right (le_max_of_le_right (le_max_right ..)))
    },rfl⟩
  · intro t h z
    simp [transverse,vector]
  · intro t h z
    rw [H.fixed t h]
    exact hn _
  · intro t h z hz
    have he := H.supp t h z hz
    rw [Prod.norm_def,max_le_iff] at he
    exact le_max_of_le_right (by linarith [he.1,he.2])

theorem Mild.window (H : Mild p R L T f) (ht : 0 < T)
    (hn : ∀ z, 0 ≤ p z) (hp : IsProbabilityMeasure (phaseDensity p))
    (hr : PhaseRegular T f) :
    ∃ s : ℝ, 0 < s ∧ s ≤ T ∧ ∃ B : NewtonData s s, B.f = f ∧ B.E = selfField f := by
  obtain ⟨P,rfl⟩ := H.classical ht hn hp hr
  exact P.has_background ht
end Picard
end
end NewtonI.VP
end
