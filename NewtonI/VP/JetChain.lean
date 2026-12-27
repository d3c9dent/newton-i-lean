import NewtonI.VP.PicardInterpolation

/-! Newton-I §1.1. Attractive analogue of CoulombR3.Section2
JetChain, JetClosed, JetJoint, JetIntegral, JetFlow. -/
open CoulombR3.Section1 CoulombR3.Section2
open CoulombR3.Section2.Background

/- JetChain -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

structure Jet (C : ℝ) (f : X → Y) (d : X → X →L[ℝ] Y) (b : X → X →L[ℝ] X →L[ℝ] Y) : Prop where
  pos : 1 ≤ C
  df : ∀ x, HasFDerivAt f (d x) x
  dd : ∀ x, HasFDerivAt d (b x) x
  bd : ∀ x, ‖d x‖ ≤ C
  bb : ∀ x, ‖b x‖ ≤ C
  lip : ∀ x y, ‖b x-b y‖ ≤ C*‖x-y‖

variable {C M : ℝ} {f : X → Y} {d : X → X →L[ℝ] Y} {b : X → X →L[ℝ] X →L[ℝ] Y}
namespace Jet
theorem mean {u : X → Y} {v : X → X →L[ℝ] Y} (h : ∀ x, HasFDerivAt u (v x) x)
    (k : ∀ x, ‖v x‖ ≤ C) (x y : X) : ‖u x-u y‖ ≤ C*‖x-y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (h z).hasFDerivWithinAt) (fun z _ => k z) convex_univ (mem_univ y) (mem_univ x)

theorem mono (h : Jet C f d b) (e : C ≤ M) : Jet M f d b :=
  ⟨h.pos.trans e,h.df,h.dd,fun x => (h.bd x).trans e,fun x => (h.bb x).trans e,
   fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))⟩

theorem act {a : X →L[ℝ] Y} {x : X} {A B : ℝ} (ha : ‖a‖ ≤ A) (hx : ‖x‖ ≤ B) :
    ‖a x‖ ≤ A*B := (a.le_opNorm x).trans (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem delta {a c : X →L[ℝ] Y} {x y : X} {A B D E : ℝ}
    (ha : ‖a‖ ≤ A) (hc : ‖a-c‖ ≤ B) (hx : ‖x-y‖ ≤ D) (hy : ‖y‖ ≤ E) :
    ‖a x-c y‖ ≤ A*D+B*E := by
  rw [show a x-c y = a (x-y)+(a-c) y by simp]
  exact (norm_add_le ..).trans (add_le_add (act ha hx) (act hc hy))

open ContinuousLinearMap
def chain (d : X → X →L[ℝ] Y) (b : X → X →L[ℝ] X →L[ℝ] Y)
    (f : X → Y) (e : Y → Y →L[ℝ] Z) (a : Y → Y →L[ℝ] Y →L[ℝ] Z) (x : X) :=
  (compL ℝ X Y Z (e (f x))).comp (b x) +
    ((compL ℝ X Y Z).flip (d x)).comp ((a (f x)).comp (d x))
def cost (C M : ℝ) := M*C + M*C*C + M*(C*C+C*C*C) + M*C*C
theorem cp (h : 1 ≤ C) (k : 1 ≤ M) : 1 ≤ cost C M := by
  unfold cost
  have hp : 0 < C := by linarith
  have hq : 0 < M := by linarith
  exact (((one_le_mul_of_one_le_of_one_le k h).trans (le_add_of_nonneg_right (by positivity))).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

theorem compose {g : Y → Z} {e : Y → Y →L[ℝ] Z} {a : Y → Y →L[ℝ] Y →L[ℝ] Z}
    (h : Jet C f d b) (k : Jet M g e a) :
    Jet (cost C M) (g ∘ f) (fun x => (e (f x)).comp (d x)) (chain d b f e a) := by
  have hc := zero_lt_one.trans_le h.pos
  have hm := zero_lt_one.trans_le k.pos
  have hp := cp h.pos k.pos
  have hn := zero_le_one.trans hp
  refine ⟨hp,fun x => (k.df _).comp x (h.df x),fun x =>
    ((k.dd _).comp x (h.df x)).clm_comp (h.dd x),?_,?_,?_⟩
  · intro x
    refine ((e _).opNorm_comp_le _).trans ((mul_le_mul (k.bd _) (h.bd x) (norm_nonneg _) hm.le).trans ?_)
    unfold cost
    exact ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))
  · intro x
    apply opNorm_le_of_unit_norm hn
    intro u hu
    apply opNorm_le_of_unit_norm hn
    intro v hv
    change ‖e (f x) (b x u v)+a (f x) (d x u) (d x v)‖ ≤ _
    refine (norm_add_le ..).trans ((add_le_add
      (act (k.bd _) (act (act (h.bb x) hu.le) hv.le))
      (act (act (k.bb _) (act (h.bd x) hu.le)) (act (h.bd x) hv.le))).trans ?_)
    unfold cost
    ring_nf
    nlinarith [mul_nonneg hm.le (pow_nonneg hc.le 2),mul_nonneg hm.le (pow_nonneg hc.le 3)]
  · intro x y
    have nn := mul_nonneg hn (norm_nonneg (x-y))
    apply opNorm_le_of_unit_norm nn
    intro u hu
    apply opNorm_le_of_unit_norm nn
    intro v hv
    have dl (w : X) (hw : ‖w‖ = 1) : ‖d x w-d y w‖ ≤ C*‖x-y‖*1 :=
      act (mean h.dd h.bb x y) hw.le
    have bl : ‖b x u v-b y u v‖ ≤ C*‖x-y‖*1*1 := act (act (h.lip x y) hu.le) hv.le
    have fl := mean h.df h.bd x y
    have el := (mean k.dd k.bb (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl hm.le)
    have al := (k.lip (f x) (f y)).trans (mul_le_mul_of_nonneg_left fl hm.le)
    change ‖(e (f x) (b x u v)+a (f x) (d x u) (d x v))-
      (e (f y) (b y u v)+a (f y) (d y u) (d y v))‖ ≤ _
    rw [add_sub_add_comm]
    refine (norm_add_le ..).trans ((add_le_add
      (delta (k.bd _) el bl (act (act (h.bb y) hu.le) hv.le))
      (delta (act (k.bb _) (act (h.bd x) hu.le))
        (delta (k.bb _) al (dl u hu) (act (h.bd y) hu.le)) (dl v hv) (act (h.bd y) hv.le))).trans_eq ?_)
    unfold cost
    ring
end Jet
end
end NewtonI.VP.Picard
end

/- JetClosed -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Jet
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {C : ℝ} {f : X → Y} {d : X → X →L[ℝ] Y}
theorem rem (hd : ∀ x, HasFDerivAt f (d x) x)
    (hl : ∀ x y, ‖d x-d y‖ ≤ C*‖x-y‖) (hc : 1 ≤ C) (x z : X) :
    ‖f (x+z)-f x-d x z‖ ≤ C*‖z‖*‖z‖ := by
  have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y _ => (hd y).hasFDerivWithinAt) (φ := d x) (C := C*‖z‖)
    (s := closedBall x ‖z‖) ?_ (convex_closedBall x ‖z‖) (mem_closedBall_self (norm_nonneg z))
    (show x+z ∈ closedBall x ‖z‖ by simp [mem_closedBall,dist_eq_norm])
  · simpa using hh
  · intro y hy
    rw [mem_closedBall,dist_eq_norm] at hy
    exact (hl y x).trans (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hc))

theorem of_rem (hc : 1 ≤ C) {x : X} {A : X →L[ℝ] Y}
    (h : ∀ z, ‖f (x+z)-f x-A z‖ ≤ C*‖z‖*‖z‖) : HasFDerivAt f A x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have hp := zero_lt_one.trans_le hc
  filter_upwards [ball_mem_nhds (0:X) (show 0 < ε/C by positivity)] with z hz
  rw [mem_ball,dist_zero_right] at hz
  exact (h z).trans (mul_le_mul_of_nonneg_right ((le_div_iff₀' hp).mp hz.le) (norm_nonneg _))

theorem limitD {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {u : ι → X → Y} {D : ι → X → X →L[ℝ] Y}
    (hc : 1 ≤ C) (hd : ∀ᶠ n in l, ∀ x, HasFDerivAt (u n) (D n x) x)
    (hb : ∀ᶠ n in l, ∀ x, ‖D n x‖ ≤ C)
    (hl : ∀ᶠ n in l, ∀ x y, ‖D n x-D n y‖ ≤ C*‖x-y‖)
    (ht : ∀ x, Tendsto (fun n => u n x) l (𝓝 (f x))) (x : X) :
    DifferentiableAt ℝ f x ∧ Tendsto (fun n => D n x) l (𝓝 (fderiv ℝ f x)) := by
  have sub (ns : ℕ → ι) (hs : Tendsto ns atTop l) :
      ∃ ms : ℕ → ℕ, DifferentiableAt ℝ f x ∧
        Tendsto (fun n => D (ns (ms n)) x) atTop (𝓝 (fderiv ℝ f x)) := by
    obtain ⟨A,_,ms,hm,ha⟩ := (isCompact_closedBall (0:X →L[ℝ] Y) C).tendsto_subseq'
      (x := fun n => D (ns n) x) (by
        apply Eventually.frequently
        filter_upwards [hs.eventually hb] with n hn using mem_closedBall_zero_iff.mpr (hn x))
    have hns := hs.comp hm.tendsto_atTop
    have he : HasFDerivAt f A x := by
      apply of_rem hc
      intro z
      apply le_of_tendsto ((((ht (x+z)).comp hns).sub ((ht x).comp hns)).sub
        ((show Continuous (fun a : X →L[ℝ] Y => a z) by fun_prop).continuousAt.tendsto.comp ha)).norm
      filter_upwards [hns.eventually hd,hns.eventually hl] with n h k using rem h k hc x z
    exact ⟨ms,he.differentiableAt,he.fderiv.symm ▸ ha⟩
  constructor
  · obtain ⟨ns,hs⟩ := exists_seq_tendsto l
    exact (sub ns hs).choose_spec.1
  · exact tendsto_of_subseq_tendsto fun ns hs => ⟨_,(sub ns hs).choose_spec.2⟩

def Good (C : ℝ) (f : X → Y) := Jet C f (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f))
theorem good {b : X → X →L[ℝ] X →L[ℝ] Y} (h : Jet C f d b) : Good C f := by
  unfold Good
  rw [show fderiv ℝ f = d from funext fun x => (h.df x).fderiv,
    show fderiv ℝ d = b from funext fun x => (h.dd x).fderiv]
  exact h

theorem closed {u : ℕ → X → Y} (h : ∀ n, Good C (u n))
    (ht : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Good C f := by
  unfold Good at *
  have a := limitD (h 0).pos (Eventually.of_forall fun n => (h n).df)
    (Eventually.of_forall fun n => (h n).bd)
    (Eventually.of_forall fun n => mean (h n).dd (h n).bb) ht
  have b := limitD (h 0).pos (Eventually.of_forall fun n => (h n).dd)
    (Eventually.of_forall fun n => (h n).bb)
    (Eventually.of_forall fun n => (h n).lip) (fun x => (a x).2)
  exact ⟨(h 0).pos,fun x => (a x).1.hasFDerivAt,fun x => (b x).1.hasFDerivAt,
    fun x => le_of_tendsto (a x).2.norm (Eventually.of_forall fun n => (h n).bd x),
    fun x => le_of_tendsto (b x).2.norm (Eventually.of_forall fun n => (h n).bb x),
    fun x y => le_of_tendsto ((b x).2.sub (b y).2).norm (Eventually.of_forall fun n => (h n).lip x y)⟩
end Jet
end
end NewtonI.VP.Picard
end

/- JetJoint -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Jet
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {C T : ℝ} {f : ℝ → X → Y} {d : ℝ → X → X →L[ℝ] Y}

theorem jointD (hc : 1 ≤ C)
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (d t x) x)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖d t x‖ ≤ C)
    (hl : ∀ t ∈ Icc 0 T, ∀ x y, ‖d t x-d t y‖ ≤ C*‖x-y‖)
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have ht (x : X) : Tendsto (fun t => f t x) (𝓝[Icc 0 T] p.1) (𝓝 (f p.1 x)) :=
    (hf.comp (continuousOn_id.prodMk (continuousOn_const (c := x)))
      (show MapsTo (fun t => (t,x)) (Icc 0 T) _ from fun _ h => ⟨h,trivial⟩)) p.1 hp.1
  haveI : (𝓝[Icc 0 T] p.1).NeBot := nhdsWithin_neBot_of_mem hp.1
  have u := (limitD hc (eventually_mem_nhdsWithin.mono hd)
    (eventually_mem_nhdsWithin.mono hb) (eventually_mem_nhdsWithin.mono hl) ht p.2).2
  rw [(hd p.1 hp.1 p.2).fderiv] at u
  have v : Tendsto Prod.fst (𝓝[Icc 0 T ×ˢ (univ : Set X)] p) (𝓝[Icc 0 T] p.1) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ h => h.1)
  apply (u.comp v).congr_dist
  have hh : Tendsto (fun q : ℝ × X => C * ‖p.2-q.2‖) (𝓝[Icc 0 T ×ˢ univ] p) (𝓝 0) := by
    simpa using (show Continuous (fun q : ℝ × X => C * ‖p.2-q.2‖) by fun_prop).continuousWithinAt
      (s := Icc 0 T ×ˢ univ) (x := p) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [dist_eq_norm]
  exact hl _ hq.1 _ _

theorem joints (h : ∀ t ∈ Icc 0 T, Good C (f t))
    (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)) (ht : 0 ≤ T) :
    ContinuousOn (uncurry (fun t => fderiv ℝ (f t))) (Icc 0 T ×ˢ univ) ∧
    ContinuousOn (uncurry (fun t => fderiv ℝ (fderiv ℝ (f t)))) (Icc 0 T ×ˢ univ) := by
  unfold Good at h
  have hp := (h 0 ⟨le_rfl,ht⟩).pos
  have a := jointD hp (fun t he => (h t he).df) (fun t he => (h t he).bd)
    (fun t he => mean (h t he).dd (h t he).bb) hf
  exact ⟨a,jointD hp (fun t he => (h t he).dd) (fun t he => (h t he).bb)
    (fun t he => (h t he).lip) a⟩

theorem integrateD (hf : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ))
    (hd : ∀ t ∈ Icc 0 T, ∀ x, HasFDerivAt (f t) (d t x) x)
    (hc : ContinuousOn (uncurry d) (Icc 0 T ×ˢ univ))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖d t x‖ ≤ C)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (he : b ∈ Icc 0 T) (x : X) :
    HasFDerivAt (fun y => ∫ r in a..b, f r y) (∫ r in a..b, d r x) x := by
  have sub := uIcc_subset_Icc ha he
  have slice {E : Type} [NormedAddCommGroup E] {g : ℝ → X → E}
      (hg : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ)) (y : X) :
      ContinuousOn (fun t => g t y) [[a,b]] :=
    hg.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨sub hr,trivial⟩)
  have aux {s : Set ℝ} (hs : s ⊆ [[a,b]]) (hm : MeasurableSet s) :
      HasFDerivAt (fun y => ∫ r in s, f r y) (∫ r in s, d r x) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y t => f t y)
      (F' := fun y t => d t y) (bound := fun _ => C) univ_mem
      (Eventually.of_forall fun y => ((slice hf y).mono hs).aestronglyMeasurable hm)
      (((slice hf x).integrableOn_compact isCompact_uIcc).mono_set hs)
      (((slice hc x).mono hs).aestronglyMeasurable hm) ?_
      ((integrableOn_const isCompact_uIcc.measure_lt_top.ne).mono_set hs) ?_
    · exact (ae_restrict_mem hm).mono fun t ht y _ => hb _ (sub (hs ht)) y
    · exact (ae_restrict_mem hm).mono fun t ht y _ => hd _ (sub (hs ht)) y
  exact (aux (Ioc_subset_Icc_self.trans (Icc_subset_uIcc)) measurableSet_Ioc).sub
    (aux (Ioc_subset_Icc_self.trans (by rw [uIcc_comm]; exact Icc_subset_uIcc)) measurableSet_Ioc)
end Jet
end
end NewtonI.VP.Picard
end

/- JetIntegral -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Jet
variable [FiniteDimensional ℝ X] {T C s : ℝ} {f : ℝ → X → X}

theorem jointValue (h : ∀ t ∈ Icc 0 T, Good C (f t))
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) :
    ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ) := by
  intro p hp
  have v : Tendsto Prod.fst (𝓝[Icc 0 T ×ˢ (univ : Set X)] p) (𝓝[Icc 0 T] p.1) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ h => h.1)
  apply ((hc p.2 p.1 hp.1).tendsto.comp v).congr_dist
  have hh : Tendsto (fun q : ℝ × X => C * ‖p.2-q.2‖) (𝓝[Icc 0 T ×ˢ univ] p) (𝓝 0) := by
    simpa using (show Continuous (fun q : ℝ × X => C * ‖p.2-q.2‖) by fun_prop).continuousWithinAt
      (s := Icc 0 T ×ˢ univ) (x := p) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [dist_eq_norm]
  unfold Good at h
  exact mean (h _ hq.1).df (h _ hq.1).bd _ _

theorem identity : Good 2 (fun x : X => x) := by
  apply good (d := fun _ => ContinuousLinearMap.id ℝ X) (b := fun _ => 0)
  exact ⟨by norm_num,fun x => hasFDerivAt_id x,fun x => hasFDerivAt_const _ _,
    fun _ => (ContinuousLinearMap.norm_id_le).trans (by norm_num),fun _ => (norm_zero (E := X →L[ℝ] X →L[ℝ] X)).le.trans (by norm_num),fun x y => by rw [sub_zero]; exact (norm_zero (E := X →L[ℝ] X →L[ℝ] X)).le.trans (by positivity)⟩

def primitive (f : ℝ → X → X) (s t : ℝ) (x : X) := x + ∫ u in s..t, f u x

theorem integrate (h : ∀ t ∈ Icc 0 T, Good C (f t)) (hs : s ∈ Icc 0 T)
    (hc : ∀ x, ContinuousOn (fun r => f r x) (Icc 0 T)) (hT : C*T ≤ 1)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Good 2 (primitive f s t) := by
  have hi := hs.1.trans hs.2
  have j := jointValue h hc
  obtain ⟨j1,j2⟩ := joints h j hi
  unfold Good at h
  let d := fun r => fderiv ℝ (f r)
  let b := fun r => fderiv ℝ (d r)
  have hd := integrateD j (fun r hr => (h r hr).df) j1 (fun r hr => (h r hr).bd) hs ht
  have hb := integrateD j1 (fun r hr => (h r hr).dd) j2 (fun r hr => (h r hr).bb) hs ht
  have hp := zero_le_one.trans (h s hs).pos
  have hw : C*|t-s| ≤ 1 :=
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ht.1,hs.2],by linarith [ht.2,hs.1]⟩) hp).trans hT
  have sub := uIcc_subset_Icc hs ht
  have bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
      (hg : ∀ u ∈ Icc 0 T, ‖g u‖ ≤ C) : ‖∫ u in s..t, g u‖ ≤ 1 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u hu => hg u (sub (uIoc_subset_uIcc hu)))).trans hw
  apply good (d := fun x => ContinuousLinearMap.id ℝ X + ∫ r in s..t, d r x)
    (b := fun x => ∫ r in s..t, b r x)
  refine ⟨by norm_num,fun x => (hasFDerivAt_id x).add (hd x),fun x => (hb x).const_add _,?_,?_,?_⟩
  · intro x
    exact (norm_add_le ..).trans ((add_le_add ContinuousLinearMap.norm_id_le
      (bound fun u hu => (h u hu).bd x)).trans (by norm_num))
  · intro x
    exact (bound fun u hu => (h u hu).bb x).trans (by norm_num)
  intro x y
  have ib (z : X) : IntervalIntegrable (fun r => b r z) volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact j2.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨sub hr,trivial⟩)
  rw [← intervalIntegral.integral_sub (ib x) (ib y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => (h r (sub (uIoc_subset_uIcc hr))).lip x y)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hw.trans (by norm_num)) (norm_nonneg _)
end Jet
end
end NewtonI.VP.Picard
end

/- JetFlow -/
section
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace NewtonI.VP.Picard
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

open Box Jet
variable {T R L s M : ℝ} {f : ℝ → PhasePoint → ℝ}

def approx (f : ℝ → PhasePoint → ℝ) (s : ℝ) : ℕ → ℝ → PhasePoint → PhasePoint
  | 0 => fun _ x => x
  | n+1 => primitive (fun t => vector f t ∘ approx f s n t) s

theorem flow_good (h : Box R L T f) (hs : s ∈ Icc 0 T)
    (hk : K R L*T ≤ 1/2) (hm : cost 2 M*T ≤ 1)
    (hf : ∀ t ∈ Icc 0 T, Good M (vector f t)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Good 2 (fun x => (h.flow hs).atPhase x t) := by
  have hi := hs.1.trans hs.2
  have H (n : ℕ) : (∀ r ∈ Icc 0 T, Good 2 (approx f s n r)) ∧
      ∀ x, ContinuousOn (fun r => approx f s n r x) (Icc 0 T) := by
    induction n with
    | zero => exact ⟨fun _ _ => Jet.identity,fun _ => continuousOn_const⟩
    | succ n ih =>
      have cj (x) := h.vc _ (ih.2 x)
      constructor
      · intro r hr
        apply integrate (f := fun u => vector f u ∘ approx f s n u) _ hs cj hm hr
        intro u hu
        exact good (Jet.compose (ih.1 u hu) (hf u hu))
      · intro x
        have ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hi).mpr (h.vi _ (ih.2 x))
        have e := intervalIntegral.continuousOn_primitive_interval' ii
          (uIcc_of_le hi ▸ hs : s ∈ [[(0:ℝ),T]])
        rw [uIcc_of_le hi] at e
        exact continuousOn_const.add e
  apply Jet.closed (u := fun n => approx f s n t) (fun n => (H n).1 t ht)
  intro x
  let u := (h.flow hs).atPhase x
  have cu : ContinuousOn u (Icc 0 T) := (h.flow hs).continuousOn _
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_const (c := x)).sub cu)
  have hn : 0 ≤ B := (norm_nonneg _).trans (hB s hs)
  have eq (n : ℕ) (r) (hr : r ∈ Icc 0 T) :
      ‖approx f s n r x-u r‖ ≤ B*(1/2:ℝ)^n := by
    induction n generalizing r with
    | zero => rw [pow_zero,mul_one]; exact hB r hr
    | succ n ih =>
      have sub := uIcc_subset_Icc hs hr
      have ix := ((h.vi _ ((H n).2 x)).mono_set sub).intervalIntegrable (a := s) (b := r)
      have iy := ((h.vi _ cu).mono_set sub).intervalIntegrable (a := s) (b := r)
      change ‖(x + ∫ v in s..r, vector f v (approx f s n v x)) - (h.flow hs).atPhase x r‖ ≤ _
      rw [(h.flow hs).equation x r hr,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub ix iy]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K R L*(B*(1/2:ℝ)^n)) ?_).trans ?_
      · intro v hv
        have hv' := sub (uIoc_subset_uIcc hv)
        exact (h.vlip v hv' _ _).trans (mul_le_mul_of_nonneg_left (ih v hv') (kp R L).le)
      · have hv := (mul_le_mul_of_nonneg_left
          (show |r-s| ≤ T from abs_le.mpr ⟨by linarith [hr.1,hs.2],by linarith [hr.2,hs.1]⟩)
          (kp R L).le).trans hk
        rw [pow_succ,mul_right_comm,mul_comm (K R L * _),← mul_assoc B]
        exact mul_le_mul_of_nonneg_left hv (by positivity)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e : Tendsto (fun n : ℕ => B*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_eq_norm]; exact eq n t ht) e
end
end NewtonI.VP.Picard
end
