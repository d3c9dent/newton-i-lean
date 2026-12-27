import NewtonI.Outside.Compare
import NewtonI.Mild.Drive
import NewtonI.Outside.Kernel

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 2000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open NewtonI.Linear NewtonI.Linear.System
set_option maxRecDepth 4000
set_option synthInstance.maxSize 8192
variable {A : Cover.Family} (R : Trial A)
variable (S : Trial A)
variable (H : (Complete A.n).Subgraph)

/-- Exterior labels of a measured set. -/
abbrev OutV (H : (Complete A.n).Subgraph) := {i : Fin A.n // i ∉ H.verts}

/-- Exterior position or velocity configuration. -/
abbrev ExtVec (H : (Complete A.n).Subgraph) := OutV (A := A) H → R3

/-- Insert measured coordinates into an exterior configuration. -/
def fillCfg (zin : Fin A.n → R3) (w : ExtVec (A := A) H) : Fin A.n → R3 :=
  fun j => if hj : j ∈ H.verts then zin j else w ⟨j, hj⟩

lemma fillCfg_in {zin : Fin A.n → R3} {w : ExtVec (A := A) H} {j : Fin A.n}
    (hj : j ∈ H.verts) : fillCfg (H := H) zin w j = zin j := by
  simp [fillCfg, hj]

lemma fillCfg_out {zin : Fin A.n → R3} {w : ExtVec (A := A) H} (i : OutV (A := A) H) :
    fillCfg (H := H) zin w i.val = w i := by
  simp [fillCfg, i.property]

lemma fillCfg_add (zin : Fin A.n → R3) (w w' : ExtVec (A := A) H) :
    fillCfg (H := H) zin (w + w') =
      fun j => fillCfg (H := H) 0 w j + fillCfg (H := H) zin w' j := by
  funext j
  by_cases hj : j ∈ H.verts
  · simp [fillCfg, hj]
  · simp [fillCfg, hj]

lemma fillCfg_smul (c : ℝ) (w : ExtVec (A := A) H) :
    fillCfg (H := H) 0 (c • w) = fun j => c • fillCfg (H := H) 0 w j := by
  funext j
  by_cases hj : j ∈ H.verts
  · simp [fillCfg, hj]
  · simp [fillCfg, hj]

/-- Signed acceleration of one exterior label. -/
def extAcc (zin : Fin A.n → R3) (w : ExtVec (A := A) H) (t : ℝ)
    (i : OutV (A := A) H) : R3 :=
  ∑ j : Fin A.n, if i.val = j then 0 else
    R.signed S (R.label s(i.val, j)) t
      (fillCfg (H := H) zin w i.val - fillCfg (H := H) zin w j)

lemma extAcc_add (zin : Fin A.n → R3) (w w' : ExtVec (A := A) H) (t : ℝ) :
    extAcc R S (H := H) zin (w + w') t =
      extAcc R S (H := H) 0 w t + extAcc R S (H := H) zin w' t := by
  funext i
  simp only [extAcc, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · simp
  · have hi : fillCfg (H := H) zin (w + w') i.val =
        fillCfg (H := H) 0 w i.val + fillCfg (H := H) zin w' i.val :=
      congrFun (fillCfg_add (H := H) zin w w') i.val
    have hj : fillCfg (H := H) zin (w + w') j =
        fillCfg (H := H) 0 w j + fillCfg (H := H) zin w' j :=
      congrFun (fillCfg_add (H := H) zin w w') j
    rw [hi, hj, ← map_add]
    congr 1
    abel

lemma extAcc_smul (c : ℝ) (w : ExtVec (A := A) H) (t : ℝ) :
    extAcc R S (H := H) 0 (c • w) t = c • extAcc R S (H := H) 0 w t := by
  funext i
  simp only [extAcc, Pi.smul_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · simp
  · have hi : fillCfg (H := H) 0 (c • w) i.val = c • fillCfg (H := H) 0 w i.val :=
      congrFun (fillCfg_smul (H := H) c w) i.val
    have hj : fillCfg (H := H) 0 (c • w) j = c • fillCfg (H := H) 0 w j :=
      congrFun (fillCfg_smul (H := H) c w) j
    rw [hi, hj, ← smul_sub, map_smul]

/-- Linear exterior operator, with measured coordinates set to zero. -/
def extL (t : ℝ) : ExtVec (A := A) H →L[ℝ] ExtVec (A := A) H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => extAcc R S (H := H) 0 w t
      map_add' := fun w w' => by
        simpa using extAcc_add R S (H := H) 0 w w' t
      map_smul' := fun c w => extAcc_smul R S (H := H) c w t }

lemma extL_apply (t : ℝ) (w : ExtVec (A := A) H) :
    extL R S (H := H) t w = extAcc R S (H := H) 0 w t :=
  rfl

/-- Inhomogeneous exterior force coming from the measured signals. -/
def extG (zin : Fin A.n → R3) (t : ℝ) : ExtVec (A := A) H :=
  extAcc R S (H := H) zin 0 t

lemma extAcc_split (zin : Fin A.n → R3) (w : ExtVec (A := A) H) (t : ℝ) :
    extAcc R S (H := H) zin w t =
      extL R S (H := H) t w + extG R S (H := H) zin t := by
  have h := extAcc_add R S (H := H) zin w 0 t
  -- zin with exterior w equals (measured 0, exterior w) plus (measured zin, exterior 0)
  have hfill : fillCfg (H := H) zin w =
      fun j => fillCfg (H := H) 0 w j + fillCfg (H := H) zin 0 j := by
    funext j
    by_cases hj : j ∈ H.verts
    · simp [fillCfg, hj]
    · simp [fillCfg, hj]
  funext i
  change extAcc R S H zin w t i =
    extAcc R S H 0 w t i + extAcc R S H zin 0 t i
  simp only [extAcc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · simp
  · have hi := congrFun hfill i.val
    have hj := congrFun hfill j
    rw [hi, hj, ← map_add]
    congr 1
    abel

lemma fillCfg_cont_ext (zin : Fin A.n → R3) (j : Fin A.n) :
    Continuous fun w : ExtVec (A := A) H => fillCfg (H := H) zin w j := by
  by_cases hj : j ∈ H.verts
  · simp [fillCfg, hj]
    exact continuous_const
  · simp [fillCfg, hj]
    exact continuous_apply (⟨j, hj⟩ : OutV (A := A) H)

lemma extL_cont : ContinuousOn (extL R S (H := H)) (R.commonSet S) := by
  refine continuousOn_clm_apply.mpr fun w => ?_
  refine continuousOn_pi.mpr fun i => ?_
  change ContinuousOn (fun t => extAcc R S (H := H) 0 w t i) (R.commonSet S)
  refine continuousOn_finsetSum _ fun j _ => ?_
  split_ifs with hij
  · exact continuousOn_const
  · have hs : ContinuousOn (R.signed S (R.label s(i.val, j))) (R.commonSet S) :=
      R.c_signed S _
    exact hs.clm_apply continuousOn_const

lemma signed_norm_bdd (e : Edge A.n) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ R.commonSet S, ‖R.signed S e t‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (R.c_signed S e).norm
  exact ⟨max 0 K, le_max_left _ _, fun t ht =>
    (hK (mem_image_of_mem _ ht)).trans (le_max_right _ _)⟩

lemma extG_aemeas {zin : ℝ → Fin A.n → R3}
    (hm : ∀ i ∈ H.verts, Measurable (fun t => zin t i)) :
    AEStronglyMeasurable (fun t => extG R S (H := H) (zin t) t)
      (volume.restrict (R.commonSet S)) := by
  have hcoord : ∀ i : OutV (A := A) H,
      AEStronglyMeasurable (fun t => extG R S H (zin t) t i)
        (volume.restrict (R.commonSet S)) := fun i => by
    change AEStronglyMeasurable
      (fun t => ∑ j : Fin A.n, if i.val = j then 0 else
        R.signed S (R.label s(i.val, j)) t
          (fillCfg (H := H) (zin t) 0 i.val - fillCfg (H := H) (zin t) 0 j))
      (volume.restrict (R.commonSet S))
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    split_ifs with hij
    · exact aestronglyMeasurable_const
    · have hz : AEStronglyMeasurable
          (fun t => fillCfg (H := H) (zin t) 0 i.val - fillCfg (H := H) (zin t) 0 j)
          (volume.restrict (R.commonSet S)) := by
        have hi0 : ∀ t, fillCfg (H := H) (zin t) 0 i.val = 0 := by
          intro t; simp [fillCfg, i.property]
        simp_rw [hi0]
        refine aestronglyMeasurable_const.sub ?_
        by_cases hj : j ∈ H.verts
        · have : (fun t => fillCfg (H := H) (zin t) 0 j) = fun t => zin t j := by
            funext t; simp [fillCfg, hj]
          rw [this]
          exact (hm j hj).aestronglyMeasurable
        · have : (fun t => fillCfg (H := H) (zin t) 0 j) = fun _ => (0 : R3) := by
            funext t; simp [fillCfg, hj]
          rw [this]
          exact aestronglyMeasurable_const
      have hs := (R.c_signed S (R.label s(i.val, j))).aestronglyMeasurable
        (μ := volume) measurableSet_Icc
      exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hs.prodMk hz)
  have hmeas : AEMeasurable (fun t => extG R S H (zin t) t)
      (volume.restrict (R.commonSet S)) := by
    rw [aemeasurable_pi_iff]
    exact fun i => (hcoord i).aemeasurable
  exact hmeas.aestronglyMeasurable

lemma extG_bdd {zin : ℝ → Fin A.n → R3}
    (hb : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin t i‖ ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ R.commonSet S,
      ‖extG R S (H := H) (zin t) t‖ ≤ M := by
  choose K hK hbK using fun e : Edge A.n => R.signed_norm_bdd S e
  refine ⟨∑ i : OutV (A := A) H, ∑ j : Fin A.n, K (R.label s(i.val, j)) * 2,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (hK _) (by norm_num), ?_⟩
  intro t ht
  have hcoord : ∀ i : OutV (A := A) H,
      ‖extG R S H (zin t) t i‖ ≤ ∑ j : Fin A.n, K (R.label s(i.val, j)) * 2 := by
    intro i
    change ‖∑ j : Fin A.n, if i.val = j then 0 else
      R.signed S (R.label s(i.val, j)) t
        (fillCfg (H := H) (zin t) 0 i.val - fillCfg (H := H) (zin t) 0 j)‖ ≤ _
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs with hij
    · simp only [norm_zero]
      exact mul_nonneg (hK _) (by norm_num)
    · have hdiff : ‖fillCfg (H := H) (zin t) 0 i.val -
          fillCfg (H := H) (zin t) 0 j‖ ≤ 2 := by
        have hi0 : fillCfg (H := H) (zin t) 0 i.val = 0 := by simp [fillCfg, i.property]
        rw [hi0, zero_sub, norm_neg]
        by_cases hj : j ∈ H.verts
        · simpa [fillCfg, hj] using (hb j hj t ht).trans (by norm_num)
        · simp [fillCfg, hj]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul (hbK _ t ht) hdiff (norm_nonneg _) (hK _)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (hK _) (by norm_num))).2 fun i => ?_
  exact (hcoord i).trans (Finset.single_le_sum
    (fun i _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hK _) (by norm_num))
    (Finset.mem_univ i))

lemma extG_int {zin : ℝ → Fin A.n → R3}
    (hm : ∀ i ∈ H.verts, Measurable (fun t => zin t i))
    (hb : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin t i‖ ≤ 1) :
    IntegrableOn (fun t => extG R S (H := H) (zin t) t) (R.commonSet S) := by
  obtain ⟨M, hM, hbd⟩ := R.extG_bdd S (H := H) hb
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (R.extG_aemeas S (H := H) hm) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hbd t ht

/-- First-order exterior system driven by the measured signals. -/
def extPhase (t : ℝ) : Endo (ExtVec (A := A) H × ExtVec (A := A) H) :=
  phase (extL R S (H := H) t)

lemma extPhase_cont : ContinuousOn (extPhase R S (H := H)) (R.commonSet S) :=
  continuousOn_clm_apply.mpr fun _ =>
    continuousOn_const.prodMk ((R.extL_cont S (H := H)).clm_apply continuousOn_const)

/-- Construct the exterior integral solution from bounded measurable signals. -/
def solveExterior
    (zin : Fin A.n → ℝ → R3)
    (hm : ∀ i ∈ H.verts, Measurable (zin i))
    (hb : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    R.Exterior S H :=
  let g : ℝ → ExtVec (A := A) H × ExtVec (A := A) H :=
    fun t => (0, extG R S (H := H) (fun i => zin i t) t)
  let P := Frame.build (R.common_zero S) (R.extPhase_cont S (H := H))
  let φ := P.drive g
  { z := fun i t => if hi : i ∈ H.verts then zin i t else (φ t).1 ⟨i, hi⟩
    v := fun i t => if hi : i ∈ H.verts then 0 else (φ t).2 ⟨i, hi⟩
    inside := fun i hi t ht => by
      simp [hi]
      exact hb i hi t ht
    meas := fun i hi => by
      have : (fun t => if hi' : i ∈ H.verts then zin i t else (φ t).1 ⟨i, hi'⟩) = zin i := by
        funext t; simp [hi]
      simpa [this] using hm i hi
    motion := fun i hi => by
      have hg : IntegrableOn g (R.commonSet S) := by
        have hgin := R.extG_int S (H := H) (zin := fun t i => zin i t)
          (fun j hj => hm j hj) hb
        exact (ContinuousLinearMap.inr ℝ (ExtVec (A := A) H) (ExtVec (A := A) H)).integrable_comp
          hgin
      have hφ : Mild (R.commonTime S) (extPhase R S (H := H)) g φ := P.mild hg
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- continuous position
        have : ContinuousOn (fun t => (φ t).1 ⟨i, hi⟩) (R.commonSet S) :=
          (continuous_apply (⟨i, hi⟩ : OutV (A := A) H)).comp_continuousOn
            (continuous_fst.comp_continuousOn hφ.continuous)
        simpa [hi] using this
      · have : ContinuousOn (fun t => (φ t).2 ⟨i, hi⟩) (R.commonSet S) :=
          (continuous_apply (⟨i, hi⟩ : OutV (A := A) H)).comp_continuousOn
            (continuous_snd.comp_continuousOn hφ.continuous)
        simpa [hi] using this
      · -- integrable acceleration
        have hforce : IntegrableOn (fun t =>
            ∑ j : Fin A.n, if i = j then 0 else
              R.signed S (R.label s(i, j)) t
                ((if hi' : i ∈ H.verts then zin i t else (φ t).1 ⟨i, hi'⟩) -
                  (if hj : j ∈ H.verts then zin j t else (φ t).1 ⟨j, hj⟩)))
            (R.commonSet S) := by
          -- acceleration equals the i-th coordinate of L pos + g
          have hposc : ContinuousOn (fun t => (φ t).1) (R.commonSet S) :=
            continuous_fst.comp_continuousOn hφ.continuous
          have hLint := apply_int (R.extL_cont S (H := H)) hposc.integrableOn_Icc
          have hsum := hLint.add (R.extG_int S (H := H)
            (zin := fun t i => zin i t) (fun j hj => hm j hj) hb)
          have hiacc : IntegrableOn (fun t =>
              (extL R S (H := H) t (φ t).1 +
                extG R S (H := H) (fun j => zin j t) t) ⟨i, hi⟩)
              (R.commonSet S) :=
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : OutV (A := A) H => R3) ⟨i, hi⟩).integrable_comp hsum
          refine hiacc.congr_fun ?_ measurableSet_Icc
          intro t ht
          have hφi : (if hi' : i ∈ H.verts then zin i t else (φ t).1 ⟨i, hi'⟩) =
              (φ t).1 ⟨i, hi⟩ := by simp [hi]
          have hfill : (fun j => if hj : j ∈ H.verts then zin j t else (φ t).1 ⟨j, hj⟩) =
              fillCfg (H := H) (fun j => zin j t) (φ t).1 := by
            funext j
            by_cases hj : j ∈ H.verts <;> simp [fillCfg, hj]
          change _ = extAcc R S H (fun j => zin j t) (φ t).1 t ⟨i, hi⟩
          exact (congrFun (R.extAcc_split S H _ _ t) ⟨i, hi⟩).symm
        exact hforce
      · intro t ht
        -- position is the integral of velocity
        have hvelc : ContinuousOn (fun u => (φ u).2) (Icc (0 : ℝ) t) :=
          (continuous_snd.comp_continuousOn hφ.continuous).mono
            (Icc_subset_Icc_right ht.2)
        have heqn := hφ.eqn t ht
        have : (φ t).1 = ∫ u in Icc (0 : ℝ) t, (φ u).2 := by
          have hfst := congrArg Prod.fst heqn
          -- φ t = ∫ (phase L φ + g) so first component is ∫ velocity
          have hφi : IntegrableOn (fun u =>
              extPhase R S (H := H) u (φ u) + g u) (Icc (0 : ℝ) t) :=
            (apply_int ((R.extPhase_cont S H).mono (Icc_subset_Icc_right ht.2))
              (hφ.continuous.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc).add
              (hg.mono_set (Icc_subset_Icc_right ht.2))
          rw [hfst, fst_integral hφi]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp [extPhase, phase_apply, g]
        have hproj := congrArg (fun w : ExtVec H => w ⟨i, hi⟩) this
        have hint : IntegrableOn (fun u => (φ u).2) (Icc (0 : ℝ) t) :=
          hvelc.integrableOn_Icc
        have hcoord :=
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : OutV (A := A) H => R3) ⟨i, hi⟩).integral_comp_comm hint
        simp only [hi, ↓reduceDIte]
        exact hproj.trans hcoord.symm
      · intro t ht
        have heqn := hφ.eqn t ht
        have hsnd := congrArg Prod.snd heqn
        have hφi : IntegrableOn (fun u =>
            extPhase R S (H := H) u (φ u) + g u) (Icc (0 : ℝ) t) :=
          (apply_int ((R.extPhase_cont S H).mono (Icc_subset_Icc_right ht.2))
            (hφ.continuous.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc).add
            (hg.mono_set (Icc_subset_Icc_right ht.2))
        have hvel : (φ t).2 =
            ∫ u in Icc (0 : ℝ) t,
              extL R S (H := H) u (φ u).1 +
                extG R S (H := H) (fun j => zin j u) u := by
          rw [hsnd, snd_integral hφi]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp [extPhase, phase_apply, g]
        have hcoord : (φ t).2 ⟨i, hi⟩ =
            ∫ u in Icc (0 : ℝ) t,
              (extL R S (H := H) u (φ u).1 +
                extG R S (H := H) (fun j => zin j u) u) ⟨i, hi⟩ := by
          rw [hvel]
          exact ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : OutV (A := A) H => R3) ⟨i, hi⟩).integral_comp_comm
            ((apply_int ((R.extL_cont S H).mono (Icc_subset_Icc_right ht.2))
              ((continuous_fst.comp_continuousOn hφ.continuous).mono
                (Icc_subset_Icc_right ht.2)).integrableOn_Icc).add
              ((R.extG_int S (H := H) (zin := fun t i => zin i t)
                (fun j hj => hm j hj) hb).mono_set (Icc_subset_Icc_right ht.2)))).symm
        have hacc : ∀ u ∈ Icc (0 : ℝ) t,
            (extL R S (H := H) u (φ u).1 +
              extG R S (H := H) (fun j => zin j u) u) ⟨i, hi⟩ =
            ∑ j : Fin A.n, if i = j then 0 else
              R.signed S (R.label s(i, j)) u
                ((if hi' : i ∈ H.verts then zin i u else (φ u).1 ⟨i, hi'⟩) -
                  (if hj : j ∈ H.verts then zin j u else (φ u).1 ⟨j, hj⟩)) := by
          intro u hu
          have hfill : (fun j => if hj : j ∈ H.verts then zin j u else (φ u).1 ⟨j, hj⟩) =
              fillCfg (H := H) (fun j => zin j u) (φ u).1 := by
            funext j
            by_cases hj : j ∈ H.verts <;> simp [fillCfg, hj]
          change _ = extAcc R S H (fun j => zin j u) (φ u).1 u ⟨i, hi⟩
          exact (congrFun (R.extAcc_split S H _ _ u) ⟨i, hi⟩).symm
        simp only [hi, ↓reduceDIte]
        rw [hcoord]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        simpa [hi] using hacc u hu }

theorem exterior_exists
    (zin : Fin A.n → ℝ → R3)
    (hm : ∀ i ∈ H.verts, Measurable (zin i))
    (hb : ∀ i ∈ H.verts, ∀ t ∈ R.commonSet S, ‖zin i t‖ ≤ 1) :
    ∃ U : R.Exterior S H, ∀ i ∈ H.verts, U.z i = zin i :=
  ⟨R.solveExterior S H zin hm hb, fun i hi => by
    funext t
    simp [solveExterior, hi]⟩

end
end NewtonI.Physical.Trial
