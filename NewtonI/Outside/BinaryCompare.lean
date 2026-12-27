import NewtonI.Outside.Binary
import NewtonI.Mild.Unique

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph Series
open scoped Classical Sym2
open NewtonI.Outside NewtonI.Outside.Scheme NewtonI.Outside.Network
open NewtonI.Linear NewtonI.Linear.System NewtonI.Dress
set_option maxRecDepth 4000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 2000000
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A) {k t : ℝ} {i v : Fin A.n}
variable {P : Ranks} {H₀ : (Complete A.n).Subgraph} {d ξ c B α : ℝ} {M : ℕ} {deep : Bool}

def pairAll (e : Edge A.n) : Finset (Outside e.l e.r) := Finset.univ
def pairAll' (e : Edge A.n) : Finset (Outside e.r e.l) := Finset.univ

lemma sum_others {n : ℕ} {i j : Fin n} (f : Fin n → R3) :
    ∑ x : Outside i j, f x.val = ∑ q ∈ others i j, f q :=
  Finset.sum_coe_sort _ _

lemma signed_arm {e : Edge A.n} (x : Outside e.l e.r) (t : ℝ) :
    R.signed S (armEdge x) t = R.signed S (R.label s(e.l,x.val)) t := by
  rw [R.signed_pair S (outside_ne x) t]
  rfl

lemma signed_arm' {e : Edge A.n} (x : Outside e.r e.l) (t : ℝ) :
    R.signed S (armEdge x) t = R.signed S (R.label s(e.r,x.val)) t := by
  rw [R.signed_pair S (outside_ne x) t]
  rfl

lemma signed_mutual (e : Edge A.n) (t : ℝ) :
    R.signed S (R.label s(e.l,e.r)) t = R.signed S e t := by
  rw [show s(e.l,e.r) = key e from rfl,
    show R.label (key e) = e from edge_key R.thre e]

lemma force_split (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (ht : t ∈ R.commonSet S) :
    ∑ j : Fin A.n, (if e.l = j then 0 else
        R.signed S (R.label s(e.l,j)) t (U.z e.l t - U.z j t)) =
      outX ((R.pairSystem S e (pairAll e) (pairAll' e)).L t
          (Dress.join (U.z e.l t) (U.z e.r t))) -
        ∑ x : Outside e.l e.r, R.signed S (armEdge x) t (U.z x.val t) := by
  have hne : e.l ≠ e.r := e.ne
  have hsum :
      ∑ j : Fin A.n, (if e.l = j then 0 else
          R.signed S (R.label s(e.l,j)) t (U.z e.l t - U.z j t)) =
        R.signed S e t (U.z e.l t - U.z e.r t) +
          ∑ q ∈ others e.l e.r,
            R.signed S (R.label s(e.l,q)) t (U.z e.l t - U.z q t) := by
    have herase : ∑ j : Fin A.n, (if e.l = j then 0 else
          R.signed S (R.label s(e.l,j)) t (U.z e.l t - U.z j t)) =
        ∑ j ∈ Finset.univ.erase e.l,
          R.signed S (R.label s(e.l,j)) t (U.z e.l t - U.z j t) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e.l)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : e.l ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [this]
    rw [herase]
    have hr : e.r ∈ Finset.univ.erase e.l := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ hr]
    have hoth : (Finset.univ.erase e.l).erase e.r = others e.l e.r := rfl
    rw [hoth, add_comm]
    congr 1
    rw [R.signed_mutual S e t]
  rw [hsum]
  have heq := (R.pair_equation S e (pairAll e) (pairAll' e) t
      (Dress.join (U.z e.l t) (U.z e.r t))).1
  rw [left_join, right_join] at heq
  rw [heq]
  have hdiag :
      ∑ x ∈ pairAll e, R.signed S (armEdge x) t (U.z e.l t) =
        ∑ q ∈ others e.l e.r, R.signed S (R.label s(e.l,q)) t (U.z e.l t) := by
    rw [pairAll, ← sum_others]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [R.signed_arm S x t]
  have hrest :
      ∑ q ∈ others e.l e.r,
          R.signed S (R.label s(e.l,q)) t (U.z e.l t - U.z q t) =
        ∑ q ∈ others e.l e.r, R.signed S (R.label s(e.l,q)) t (U.z e.l t) -
          ∑ q ∈ others e.l e.r, R.signed S (R.label s(e.l,q)) t (U.z q t) := by
    simp_rw [map_sub]
    exact Finset.sum_sub_distrib _ _
  rw [hrest, ← hdiag]
  have hz :
      ∑ x : Outside e.l e.r, R.signed S (armEdge x) t (U.z x.val t) =
        ∑ q ∈ others e.l e.r, R.signed S (R.label s(e.l,q)) t (U.z q t) := by
    rw [← sum_others]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [R.signed_arm S x t]
  rw [hz]
  simp [pairAll]
  abel

lemma force_split' (U : R.Exterior S H₀) (e : Edge A.n)
    (hr : e.r ∉ H₀.verts) (ht : t ∈ R.commonSet S) :
    ∑ j : Fin A.n, (if e.r = j then 0 else
        R.signed S (R.label s(e.r,j)) t (U.z e.r t - U.z j t)) =
      outY ((R.pairSystem S e (pairAll e) (pairAll' e)).L t
          (Dress.join (U.z e.l t) (U.z e.r t))) -
        ∑ x : Outside e.r e.l, R.signed S (armEdge x) t (U.z x.val t) := by
  have hne : e.l ≠ e.r := e.ne
  have hsum :
      ∑ j : Fin A.n, (if e.r = j then 0 else
          R.signed S (R.label s(e.r,j)) t (U.z e.r t - U.z j t)) =
        R.signed S e t (U.z e.r t - U.z e.l t) +
          ∑ q ∈ others e.r e.l,
            R.signed S (R.label s(e.r,q)) t (U.z e.r t - U.z q t) := by
    have herase : ∑ j : Fin A.n, (if e.r = j then 0 else
          R.signed S (R.label s(e.r,j)) t (U.z e.r t - U.z j t)) =
        ∑ j ∈ Finset.univ.erase e.r,
          R.signed S (R.label s(e.r,j)) t (U.z e.r t - U.z j t) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e.r)]
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : e.r ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [this]
    rw [herase]
    have hl : e.l ∈ Finset.univ.erase e.r := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ hl]
    have hoth : (Finset.univ.erase e.r).erase e.l = others e.r e.l := rfl
    rw [hoth, add_comm]
    congr 1
    have : R.signed S (R.label s(e.r,e.l)) t = R.signed S e t := by
      rw [Sym2.eq_swap, R.signed_mutual S e t]
    rw [this]
  rw [hsum]
  have heq := (R.pair_equation S e (pairAll e) (pairAll' e) t
      (Dress.join (U.z e.l t) (U.z e.r t))).2
  rw [left_join, right_join] at heq
  rw [heq]
  have hdiag :
      ∑ x ∈ pairAll' e, R.signed S (armEdge x) t (U.z e.r t) =
        ∑ q ∈ others e.r e.l, R.signed S (R.label s(e.r,q)) t (U.z e.r t) := by
    rw [pairAll', ← sum_others]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [R.signed_arm' S x t]
  have hrest :
      ∑ q ∈ others e.r e.l,
          R.signed S (R.label s(e.r,q)) t (U.z e.r t - U.z q t) =
        ∑ q ∈ others e.r e.l, R.signed S (R.label s(e.r,q)) t (U.z e.r t) -
          ∑ q ∈ others e.r e.l, R.signed S (R.label s(e.r,q)) t (U.z q t) := by
    simp_rw [map_sub]
    exact Finset.sum_sub_distrib _ _
  rw [hrest, ← hdiag]
  have hz :
      ∑ x : Outside e.r e.l, R.signed S (armEdge x) t (U.z x.val t) =
        ∑ q ∈ others e.r e.l, R.signed S (R.label s(e.r,q)) t (U.z q t) := by
    rw [← sum_others]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [R.signed_arm' S x t]
  rw [hz]
  simp [pairAll']
  abel

def pairPos (U : R.Exterior S H₀) (e : Edge A.n) (t : ℝ) : Phase :=
  Dress.join (U.z e.l t) (U.z e.r t)
def pairVel (U : R.Exterior S H₀) (e : Edge A.n) (t : ℝ) : Phase :=
  Dress.join (U.v e.l t) (U.v e.r t)
def pairIn (U : R.Exterior S H₀) (e : Edge A.n) (t : ℝ) : Phase :=
  Dress.join
    (-∑ x : Outside e.l e.r, R.signed S (armEdge x) t (U.z x.val t))
    (-∑ x : Outside e.r e.l, R.signed S (armEdge x) t (U.z x.val t))

lemma signed_apply_aemeas (U : R.Exterior S H₀) (f : Edge A.n) (i : Fin A.n) :
    AEStronglyMeasurable (fun t => R.signed S f t (U.z i t))
      (volume.restrict (R.commonSet S)) :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (((R.c_signed S f).aestronglyMeasurable measurableSet_Icc).prodMk
      (Exterior.aemeas_z (R := R) (S := S) U i).aestronglyMeasurable)

lemma pairIn_aemeas (U : R.Exterior S H₀) (e : Edge A.n) :
    AEStronglyMeasurable (R.pairIn S U e) (volume.restrict (R.commonSet S)) := by
  have hL : AEStronglyMeasurable (fun t =>
      -∑ x : Outside e.l e.r, R.signed S (armEdge x) t (U.z x.val t))
      (volume.restrict (R.commonSet S)) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun x _ =>
      R.signed_apply_aemeas S U (armEdge x) x.val).neg
  have hR : AEStronglyMeasurable (fun t =>
      -∑ x : Outside e.r e.l, R.signed S (armEdge x) t (U.z x.val t))
      (volume.restrict (R.commonSet S)) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun x _ =>
      R.signed_apply_aemeas S U (armEdge x) x.val).neg
  exact (injX.continuous.comp_aestronglyMeasurable hL).add
    (injY.continuous.comp_aestronglyMeasurable hR) |>.congr
    (Eventually.of_forall fun t => by simp [pairIn, Dress.join])

lemma pair_rest (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts) :
    R.pairPos S U e 0 = 0 ∧ R.pairVel S U e 0 = 0 := by
  have zl := (Exterior.rest (R := R) (S := S) U e.l hl).1
  have zr := (Exterior.rest (R := R) (S := S) U e.r hr).1
  have vl := (Exterior.rest (R := R) (S := S) U e.l hl).2
  have vr := (Exterior.rest (R := R) (S := S) U e.r hr).2
  constructor
  · simp [pairPos, Dress.join, zl, zr]
  · simp [pairVel, Dress.join, vl, vr]

lemma join_cont : Continuous fun p : R3 × R3 => Dress.join p.1 p.2 :=
  (injX.continuous.comp continuous_fst).add (injY.continuous.comp continuous_snd)

lemma pair_pos_int (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts)
    (ht : t ∈ R.commonSet S) :
    R.pairPos S U e t = ∫ u in Icc (0:ℝ) t, R.pairVel S U e u := by
  have hl' := (U.motion e.l hl).pos t ht
  have hr' := (U.motion e.r hr).pos t ht
  simp only [pairPos, pairVel, Dress.join, hl', hr']
  have hL : IntegrableOn (U.v e.l) (Icc (0:ℝ) t) volume :=
    ((U.motion e.l hl).cv.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  have hR : IntegrableOn (U.v e.r) (Icc (0:ℝ) t) volume :=
    ((U.motion e.r hr).cv.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
  rw [← injX.integral_comp_comm hL, ← injY.integral_comp_comm hR,
    ← integral_add (injX.integrable_comp hL) (injY.integrable_comp hR)]

lemma pairIn_bdd (U : R.Exterior S H₀) (e : Edge A.n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ R.commonSet S, ‖R.pairIn S U e t‖ ≤ M := by
  have hz : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ R.commonSet S, ‖U.z i t‖ ≤ C := by
    intro i
    by_cases hi : i ∈ H₀.verts
    · exact ⟨1, by norm_num, fun t ht => U.inside i hi t ht⟩
    · obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
        (Exterior.cz_ext (R := R) (S := S) U hi).norm
      exact ⟨max 0 C, le_max_left _ _, fun t ht =>
        (hC (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩
  choose C hC hb using hz
  have hk : ∀ f : Edge A.n, ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ R.commonSet S, ‖R.signed S f t‖ ≤ K := by
    intro f
    obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (R.c_signed S f).norm
    exact ⟨max 0 K, le_max_left _ _, fun t ht =>
      (hK (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩
  choose K hK hbK using hk
  refine ⟨(∑ x : Outside e.l e.r, K (armEdge x) * C x.val) +
      ∑ x : Outside e.r e.l, K (armEdge x) * C x.val, ?_, ?_⟩
  · exact add_nonneg
      (Finset.sum_nonneg fun x _ => mul_nonneg (hK _) (hC _))
      (Finset.sum_nonneg fun x _ => mul_nonneg (hK _) (hC _))
  · intro t ht
    have hφ := phase_le (R.pairIn S U e t)
    have hL : ‖∑ x : Outside e.l e.r, R.signed S (armEdge x) t (U.z x.val t)‖ ≤
        ∑ x : Outside e.l e.r, K (armEdge x) * C x.val := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hbK _ t ht) (hb _ t ht) (norm_nonneg _) (hK _))
    have hR : ‖∑ x : Outside e.r e.l, R.signed S (armEdge x) t (U.z x.val t)‖ ≤
        ∑ x : Outside e.r e.l, K (armEdge x) * C x.val := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hbK _ t ht) (hb _ t ht) (norm_nonneg _) (hK _))
    have := hφ
    simp [pairIn, left_join, right_join, norm_neg] at this
    exact this.trans (add_le_add hL hR)

lemma pairIn_int (U : R.Exterior S H₀) (e : Edge A.n) :
    IntegrableOn (R.pairIn S U e) (R.commonSet S) := by
  obtain ⟨M, hM, hb⟩ := R.pairIn_bdd S U e
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (R.pairIn_aemeas S U e) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hb t ht

lemma pair_force (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts)
    {u : ℝ} (hu : u ∈ R.commonSet S) :
    Dress.join
      (∑ j : Fin A.n, if e.l = j then 0 else
        R.signed S (R.label s(e.l,j)) u (U.z e.l u - U.z j u))
      (∑ j : Fin A.n, if e.r = j then 0 else
        R.signed S (R.label s(e.r,j)) u (U.z e.r u - U.z j u)) =
    (R.pairSystem S e (pairAll e) (pairAll' e)).L u (R.pairPos S U e u) +
      R.pairIn S U e u := by
  apply pair_ext
  · have := R.force_split S U e hl hu
    simp [pairPos, pairIn, left_join, map_add] at this ⊢
    convert this using 1
    simp [sub_eq_add_neg]
  · have := R.force_split' S U e hr hu
    simp [pairPos, pairIn, right_join, map_add] at this ⊢
    convert this using 1
    simp [sub_eq_add_neg]

lemma pair_vel_int (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts)
    (ht : t ∈ R.commonSet S) :
    R.pairVel S U e t =
      ∫ u in Icc (0:ℝ) t,
        (R.pairSystem S e (pairAll e) (pairAll' e)).L u (R.pairPos S U e u) +
          R.pairIn S U e u := by
  have hvL := (U.motion e.l hl).vel t ht
  have hvR := (U.motion e.r hr).vel t ht
  have hLint : IntegrableOn (fun u =>
      ∑ j : Fin A.n, if e.l = j then 0 else
        R.signed S (R.label s(e.l,j)) u (U.z e.l u - U.z j u))
      (Icc (0:ℝ) t) volume :=
    (U.motion e.l hl).acc.mono_set (Icc_subset_Icc_right ht.2)
  have hRint : IntegrableOn (fun u =>
      ∑ j : Fin A.n, if e.r = j then 0 else
        R.signed S (R.label s(e.r,j)) u (U.z e.r u - U.z j u))
      (Icc (0:ℝ) t) volume :=
    (U.motion e.r hr).acc.mono_set (Icc_subset_Icc_right ht.2)
  simp only [pairVel, Dress.join, hvL, hvR]
  rw [← injX.integral_comp_comm hLint, ← injY.integral_comp_comm hRint,
    ← integral_add (injX.integrable_comp hLint) (injY.integrable_comp hRint)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu' : u ∈ R.commonSet S := ⟨hu.1, hu.2.trans ht.2⟩
  exact R.pair_force S U e hl hr hu'

lemma pairPos_cont (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts) :
    ContinuousOn (R.pairPos S U e) (R.commonSet S) :=
  (injX.continuous.comp_continuousOn
      (Exterior.cz_ext (R := R) (S := S) U hl)).add
    (injY.continuous.comp_continuousOn
      (Exterior.cz_ext (R := R) (S := S) U hr))

lemma pairVel_cont (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts) :
    ContinuousOn (R.pairVel S U e) (R.commonSet S) :=
  (injX.continuous.comp_continuousOn
      (Exterior.cv_ext (R := R) (S := S) U hl)).add
    (injY.continuous.comp_continuousOn
      (Exterior.cv_ext (R := R) (S := S) U hr))

lemma pair_phase_cont (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts) :
    ContinuousOn (fun u => (R.pairPos S U e u, R.pairVel S U e u))
      (R.commonSet S) :=
  (R.pairPos_cont S U e hl hr).prodMk (R.pairVel_cont S U e hl hr)

lemma pair_drive_int (U : R.Exterior S H₀) (e : Edge A.n) :
    IntegrableOn (fun u => ((0 : Phase), R.pairIn S U e u)) (R.commonSet S) :=
  (ContinuousLinearMap.inr ℝ Phase Phase).integrable_comp (R.pairIn_int S U e)

set_option maxHeartbeats 4000000 in
lemma pair_mild (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts) :
    Mild (R.commonTime S)
      (fun t => phase ((R.pairSystem S e (pairAll e) (pairAll' e)).L t))
      (fun u => ((0 : Phase), R.pairIn S U e u))
      (fun u => (R.pairPos S U e u, R.pairVel S U e u)) := by
  refine ⟨R.pair_phase_cont S U e hl hr, ?_⟩
  intro s hs
  have hp := R.pair_pos_int S U e hl hr hs
  have hvel := R.pair_vel_int S U e hl hr hs
  have hφi : IntegrableOn (fun u =>
      phase ((R.pairSystem S e (pairAll e) (pairAll' e)).L u)
        (R.pairPos S U e u, R.pairVel S U e u) +
          ((0 : Phase), R.pairIn S U e u))
      (Icc (0:ℝ) s) volume :=
    (apply_int
      (((R.pairSystem S e (pairAll e) (pairAll' e)).phase_cont).mono
        (Icc_subset_Icc_right hs.2))
      ((R.pair_phase_cont S U e hl hr).mono
        (Icc_subset_Icc_right hs.2)).integrableOn_Icc).add
      ((R.pair_drive_int S U e).mono_set (Icc_subset_Icc_right hs.2))
  apply Prod.ext
  · change R.pairPos S U e s =
      (∫ u in Icc (0:ℝ) s,
        phase ((R.pairSystem S e (pairAll e) (pairAll' e)).L u)
          (R.pairPos S U e u, R.pairVel S U e u) +
            ((0 : Phase), R.pairIn S U e u)).1
    rw [hp, fst_integral hφi]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [phase_apply]
  · change R.pairVel S U e s =
      (∫ u in Icc (0:ℝ) s,
        phase ((R.pairSystem S e (pairAll e) (pairAll' e)).L u)
          (R.pairPos S U e u, R.pairVel S U e u) +
            ((0 : Phase), R.pairIn S U e u)).2
    rw [hvel, snd_integral hφi]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [phase_apply]

set_option maxHeartbeats 4000000 in
lemma pair_duhamel (U : R.Exterior S H₀) (e : Edge A.n)
    (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts)
    (ht : t ∈ R.commonSet S) :
    R.pairPos S U e t =
      ∫ u in (0:ℝ)..t,
        (R.pairSystem S e (pairAll e) (pairAll' e)).response t u
          (R.pairIn S U e u) := by
  let Sys := R.pairSystem S e (pairAll e) (pairAll' e)
  have hm := R.pair_mild S U e hl hr
  have hrep := hm.representation (R.pair_drive_int S U e) Sys.frame ht
  have hmap : IntegrableOn
      (fun u => Sys.frame.map t u (((0 : Phase), R.pairIn S U e u)))
      (Icc (0:ℝ) t) volume :=
    apply_int ((Sys.transfer_ct t).mono (Icc_subset_Icc_right ht.2))
      ((R.pair_drive_int S U e).mono_set (Icc_subset_Icc_right ht.2))
  have hpos : R.pairPos S U e t =
      (∫ u in Icc (0:ℝ) t,
        Sys.frame.map t u (((0 : Phase), R.pairIn S U e u))).1 :=
    congrArg Prod.fst hrep
  have hset :
      (∫ u in Icc (0:ℝ) t,
        Sys.frame.map t u ((0 : Phase), R.pairIn S U e u)).1 =
      ∫ u in Icc (0:ℝ) t, Sys.response t u (R.pairIn S U e u) := by
    rw [fst_integral hmap]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [Linear.System.response, Linear.System.X, Linear.System.transfer]
  rw [hpos, hset]
  exact icc_interval ht.1 _

lemma pair_bound {e : Edge A.n}
    (a : R.DiagReady P c B α ξ (diagCost A))
    (b : S.DiagReady P c B α ξ (diagCost A))
    (hcell : R.SameCell S e) (hn : Allowance R.N c ξ)
    (hp : A.b^diagPower A ≤ R.N^(ξ/8))
    (U : R.Exterior S H₀) (hl : e.l ∉ H₀.verts) (hr : e.r ∉ H₀.verts)
    (ht : t ∈ R.commonSet S) :
    ‖R.pairPos S U e t‖ₑ ≤
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (R.N^(6*ξ) * (t-u)) *
        ‖R.pairIn S U e u‖ₑ := by
  have hi := R.pairIn_int S U e
  rw [R.pair_duhamel S U e hl hr ht]
  have hs := R.common_uIcc S ht
  have hc : AEStronglyMeasurable (fun u =>
      (R.pairSystem S e (pairAll e) (pairAll' e)).response t u
        (R.pairIn S U e u)) (volume.restrict (Icc 0 t)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((((R.pairSystem S e (pairAll e) (pairAll' e)).response_ct t).mono
        (Icc_subset_Icc_right ht.2)).aestronglyMeasurable measurableSet_Icc |>.prodMk
        ((R.pairIn_aemeas S U e).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)))
  rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine setLIntegral_mono' measurableSet_Icc fun u hu => ?_
  have hu' : u ∈ R.commonSet S := ⟨hu.1, hu.2.trans ht.2⟩
  have hbnd := (R.joint_binary_bound S a b hcell hn hp (pairAll e) (pairAll' e) hu' ht).2
  have hmul : ‖(R.pairSystem S e (pairAll e) (pairAll' e)).response t u
        (R.pairIn S U e u)‖ ≤
      (R.N^(6*ξ) * |t-u|) * ‖R.pairIn S U e u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hbnd (norm_nonneg _))
  have habs : |t-u| = t-u := abs_of_nonneg (sub_nonneg.mpr hu.2)
  rw [habs] at hmul
  have hnn : 0 ≤ R.N^(6*ξ) * (t-u) :=
    mul_nonneg (Real.rpow_nonneg R.nn.le _) (sub_nonneg.mpr hu.2)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
  rw [ENNReal.ofReal_mul hnn, ofReal_norm]

lemma partner_out
    (hval : (R.scheme S P H₀ d M ξ deep).Valid)
    (hi : i ∉ H₀.verts) (hv : i ≠ v) (hb : s(i,v) ∈ R.binarySet) :
    v ∉ H₀.verts :=
  Scheme.outside_pair (A := R.scheme S P H₀ d M ξ deep) hval hi hb

lemma pairIn_bound (hk : 1 ≤ k) (U : R.Exterior S H₀) (e : Edge A.n)
    (ht : t ∈ R.commonSet S) :
    ‖R.pairIn S U e t‖ₑ ≤
      (∑ x : Outside e.l e.r, R.word S k s(e.l,x.val) t * ‖U.z x.val t‖ₑ) +
        ∑ x : Outside e.r e.l, R.word S k s(e.r,x.val) t * ‖U.z x.val t‖ₑ := by
  have hφ : ‖R.pairIn S U e t‖ ≤
      ‖∑ x : Outside e.l e.r, R.signed S (armEdge x) t (U.z x.val t)‖ +
        ‖∑ x : Outside e.r e.l, R.signed S (armEdge x) t (U.z x.val t)‖ := by
    have := phase_le (R.pairIn S U e t)
    simpa [pairIn, left_join, right_join, norm_neg] using this
  have hL : ‖∑ x : Outside e.l e.r, R.signed S (armEdge x) t (U.z x.val t)‖ₑ ≤
      ∑ x : Outside e.l e.r, R.word S k s(e.l,x.val) t * ‖U.z x.val t‖ₑ := by
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hn : ‖R.signed S (armEdge x) t (U.z x.val t)‖ₑ ≤
        ‖R.signed S (armEdge x) t‖ₑ * ‖U.z x.val t‖ₑ := by
      simp only [eNorm_eq_nnNorm]
      exact_mod_cast ContinuousLinearMap.le_opNNNorm _ _
    refine hn.trans (mul_le_mul' ?_ le_rfl)
    have hs := R.signed_word S hk ht (armEdge x)
    rwa [key, show s((armEdge x).l, (armEdge x).r) = s(e.l, x.val) from key_make (outside_ne x)] at hs
  have hR : ‖∑ x : Outside e.r e.l, R.signed S (armEdge x) t (U.z x.val t)‖ₑ ≤
      ∑ x : Outside e.r e.l, R.word S k s(e.r,x.val) t * ‖U.z x.val t‖ₑ := by
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hn : ‖R.signed S (armEdge x) t (U.z x.val t)‖ₑ ≤
        ‖R.signed S (armEdge x) t‖ₑ * ‖U.z x.val t‖ₑ := by
      simp only [eNorm_eq_nnNorm]
      exact_mod_cast ContinuousLinearMap.le_opNNNorm _ _
    refine hn.trans (mul_le_mul' ?_ le_rfl)
    have hs := R.signed_word S hk ht (armEdge x)
    rwa [key, show s((armEdge x).l, (armEdge x).r) = s(e.r, x.val) from key_make (outside_ne x)] at hs
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hφ).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
  exact add_le_add hL hR

end
end NewtonI.Physical.Trial
