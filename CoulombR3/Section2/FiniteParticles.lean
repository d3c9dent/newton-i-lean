import CoulombR3.Section2.RoughIntegralFlow
import Mathlib.Analysis.ODE.ExistUnique
import CoulombR3.Section1.Bulk
import CoulombR3.Section1.Secant

open MeasureTheory Set Filter
open scoped Topology NNReal
namespace CoulombR3.Section2.Particles
open CoulombR3.Section1
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ}
abbrev State (n : ℕ) := Fin n → PhasePoint
def diff (z : State n) (i j : Fin n) := (z i).1 - (z j).1
def rhs (z : State n) : State n := fun i =>
  ((z i).2,(n:ℝ)⁻¹ • ∑ j, coulombK (diff z i j))
def energy (z : State n) : ℝ :=
  (∑ i, (1/2:ℝ)*‖(z i).2‖^2) + ((n:ℝ)⁻¹ / 2) * ∑ i, ∑ j, ‖diff z i j‖⁻¹
def safe (d : ℝ) := {z : State n | ∀ i j, i ≠ j → d < ‖diff z i j‖}

theorem open_safe (d : ℝ) : IsOpen (safe (n:=n) d) := by
  simp only [safe,ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by unfold diff; fun_prop)

theorem rhs_lip {d : ℝ} (hd : 0 < d) (hn : 0 < (n:ℝ)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (rhs (n:=n)) (safe d) := by
  let L := secantKernel 2 (n:ℝ) d d
  have hl : 0 ≤ L := by unfold L secantKernel; positivity
  refine ⟨⟨max 1 (n*(2*L)),by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  simp only [dist_eq_norm]
  change ‖rhs z - rhs w‖ ≤ max 1 (n*(2*L)) * ‖z-w‖
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [Pi.sub_apply,rhs,Prod.mk_sub_mk,Prod.norm_def]
  apply max_le
  · exact (norm_snd_le (z i - w i)).trans ((norm_le_pi_norm (z-w) i).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)))
  rw [← smul_sub,← Finset.sum_sub_distrib,Finset.smul_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (b:= ∑ _j : Fin n, 2*L*‖z-w‖)
  · apply Finset.sum_le_sum
    intro j _
    by_cases e : i = j
    · subst j
      simp [diff]
      positivity
    have h1 := hz i j e
    have h2 := hw i j e
    apply (norm_coulombK_sub_le hn (norm_pos_iff.mp (hd.trans h1)) (norm_pos_iff.mp (hd.trans h2))).trans
    have h3 : secantKernel 2 n ‖diff z i j‖ ‖diff w i j‖ ≤ L := by
      unfold L secantKernel
      gcongr
    have h4 (j : Fin n) : ‖(z j).1 - (w j).1‖ ≤ ‖z-w‖ :=
      (norm_fst_le (z j-w j)).trans (norm_le_pi_norm (z-w) j)
    have h5 : ‖diff z i j - diff w i j‖ ≤ 2 * ‖z-w‖ := by
      unfold diff
      rw [sub_sub_sub_comm]
      exact (norm_sub_le ..).trans (by linarith [h4 i,h4 j])
    rw [show 2*L*‖z-w‖ = L*(2*‖z-w‖) by ring]
    exact mul_le_mul h3 h5 (norm_nonneg _) hl
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

private theorem reciprocal {d : ℝ → R3} {t : ℝ} (v : ℝ → R3)
    (hdt : HasDerivAt d (v t) t) (hnorm_pos : 0 < ‖d t‖) :
    HasDerivAt (fun s => ‖d s‖⁻¹) (-inner ℝ (v t) (coulombK (d t))) t := by
    have hnorm_sq : HasDerivAt (fun s => ‖d s‖ ^ 2) (2 * inner ℝ (d t) (v t)) t := by
      have h1 := hdt.inner ℝ hdt
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1
      rw [real_inner_comm (v t) (d t)]
      ring
    have hnorm : HasDerivAt (fun s => ‖d s‖) (‖d t‖⁻¹ * inner ℝ (d t) (v t)) t := by
      have hsqrt := Real.hasDerivAt_sqrt (ne_of_gt (pow_pos hnorm_pos 2))
      have hcomp := hsqrt.comp t hnorm_sq
      have heq : (Real.sqrt ∘ fun s => ‖d s‖ ^ 2) = fun s => ‖d s‖ := by
        funext s; exact Real.sqrt_sq (norm_nonneg (d s))
      rw [heq] at hcomp
      refine hcomp.congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg (d t))]
      field_simp [ne_of_gt hnorm_pos]
    have hinv := hnorm.inv (ne_of_gt hnorm_pos)
    refine hinv.congr_deriv ?_
    unfold coulombK
    rw [real_inner_smul_right, real_inner_comm (v t)]
    field_simp [ne_of_gt hnorm_pos]


theorem energy_deriv {z : ℝ → State n} {t : ℝ}
    (h : HasDerivAt z (rhs (z t)) t)
    (hs : ∀ i j, i ≠ j → 0 < ‖diff (z t) i j‖) :
    HasDerivAt (fun r => energy (z r)) 0 t := by
  let P := z t
  let w (i j : Fin n) := inner ℝ (P i).2 (coulombK (diff P i j))
  have hk (i : Fin n) : HasDerivAt (fun r => (1/2:ℝ)*‖(z r i).2‖^2)
      ((n:ℝ)⁻¹ * ∑ j, w i j) t := by
    have hv : HasDerivAt (fun r => (z r i).2) (rhs (z t) i).2 t :=
      (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h i)
    have H := (hv.inner ℝ hv).const_mul (1/2:ℝ)
    simp only [real_inner_self_eq_norm_sq] at H
    refine H.congr_deriv ?_
    unfold rhs
    simp only [real_inner_comm _ ((n:ℝ)⁻¹ • _), real_inner_smul_right,inner_sum]
    unfold w P
    ring
  have hp (i j : Fin n) : HasDerivAt (fun r => ‖diff (z r) i j‖⁻¹)
      (-(w i j + w j i)) t := by
    by_cases e : i = j
    · subst j
      simp [diff,w,coulombK]
      exact hasDerivAt_const _ _
    have hx : HasDerivAt (fun r => diff (z r) i j) ((P i).2 - (P j).2) t :=
      (((ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h i)).sub
        ((ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h j)))
    refine (reciprocal (fun r => (z r i).2 - (z r j).2) hx (hs i j e)).congr_deriv ?_
    have he : diff P j i = -diff P i j := by unfold diff; abel
    unfold w
    rw [he,coulombK_neg,inner_neg_right,inner_sub_left,sub_eq_add_neg]
  have h1 := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => hk i)
  have h2 := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => hp i j))
  refine (h1.add (h2.const_mul ((n:ℝ)⁻¹ / 2))).congr_deriv ?_
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun i j => w j i)]
  ring


theorem en_nonneg (z : State n) : 0 ≤ energy z := by
  unfold energy
  positivity

theorem pair_le (z : State n) (i j : Fin n) :
    (n:ℝ)⁻¹ / 2 * ‖diff z i j‖⁻¹ ≤ energy z := by
  unfold energy
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.single_le_sum (f:=fun k => ‖diff z i k‖⁻¹) (fun _ _ => by positivity)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun k => ∑ l, ‖diff z k l‖⁻¹)
      (fun _ _ => by positivity) (Finset.mem_univ i))

theorem speed_le (z : State n) (i : Fin n) :
    (1/2:ℝ) * ‖(z i).2‖^2 ≤ energy z := by
  unfold energy
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact Finset.single_le_sum (f:=fun k => (1/2:ℝ)*‖(z k).2‖^2) (fun _ _ => by positivity) (Finset.mem_univ i)

def radius (z : State n) := (n:ℝ)⁻¹ / 2 / (energy z + 1)

theorem safe_energy (z : State n) (hs : ∀ i j, i ≠ j → 0 < ‖diff z i j‖) :
    z ∈ safe (radius z) := by
  intro i j hij
  unfold radius
  rw [div_lt_iff₀ (by linarith [en_nonneg z] : 0 < energy z + 1),mul_comm]
  rw [← div_lt_iff₀ (hs i j hij),div_eq_mul_inv _ ‖diff z i j‖]
  exact lt_add_of_le_of_pos (pair_le z i j) zero_lt_one

theorem conservation {z : ℝ → State n} {t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d)
    (hz : ContinuousOn z (Icc 0 t))
    (hs : ∀ r ∈ Icc 0 t, ∀ i j, i ≠ j → d ≤ ‖diff (z r) i j‖)
    (h : ∀ r ∈ Ioo 0 t, HasDerivAt z (rhs (z r)) r) :
    energy (z t) = energy (z 0) := by
  have hc (i j : Fin n) : ContinuousOn (fun r => ‖diff (z r) i j‖⁻¹) (Icc 0 t) := by
    by_cases e : i = j
    · subst j; simp [diff,continuousOn_const]
    exact (show ContinuousOn (fun r => ‖diff (z r) i j‖) (Icc 0 t) by unfold diff; fun_prop).inv₀
      (fun r hr => (hd.trans_le (hs r hr i j e)).ne')
  have he : ContinuousOn (fun r => energy (z r)) (Icc 0 t) := by
    unfold energy
    apply ContinuousOn.add
    · exact continuousOn_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => (continuousOn_const (c:=(1/2:ℝ))).mul
        ((((continuous_apply i).comp_continuousOn hz).snd.norm).pow 2)
    exact continuousOn_const.mul (continuousOn_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      continuousOn_finsetSum (Finset.univ : Finset (Fin n)) fun j _ => hc i j)
  have he' (r) (hr : r ∈ Ioo 0 t) := energy_deriv (h r hr)
    (fun i j h => hd.trans_le (hs r (Ioo_subset_Icc_self hr) i j h))
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht he he' intervalIntegrable_const
  simpa [sub_eq_zero] using H.symm


theorem no_exit {T : ℝ} (_ht : 0 ≤ T) {z : ℝ → State n}
    (hz : ContinuousOn z (Icc 0 T))
    (hn : 0 < (n:ℝ))
    (hi : ∀ i j, i ≠ j → 0 < ‖diff (z 0) i j‖)
    (he : ∀ t ∈ Icc 0 T, z t ∈ safe (radius (z 0)) → HasDerivAt z (rhs (z t)) t) :
    ∀ t ∈ Icc 0 T, z t ∈ safe (radius (z 0)) := by
  let d := radius (z 0)
  have hd : 0 < d := div_pos (by positivity) (by linarith [en_nonneg (z 0)])
  let bad := {r | r ∈ Icc 0 T ∧ z r ∈ (safe d)ᶜ}
  have hb : IsCompact bad := isCompact_Icc.of_isClosed_subset
    (hz.preimage_isClosed_of_isClosed isClosed_Icc (open_safe d).isClosed_compl) (fun _ h => h.1)
  intro t h
  by_contra hn'
  obtain ⟨u,hu,hm⟩ := hb.exists_isLeast ⟨t,h,hn'⟩
  have h0 : 0 < u := lt_of_le_of_ne hu.1.1 (by
    intro e; subst u; exact hu.2 (safe_energy _ hi))
  have sub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.1.2
  have prev (r) (hr : r ∈ Ico 0 u) : z r ∈ safe d := by
    by_contra hbad
    exact hr.2.not_ge (hm (show r ∈ bad from ⟨sub ⟨hr.1,hr.2.le⟩,hbad⟩))
  have close (r) (hr : r ∈ Icc 0 u) (i j) (hij : i ≠ j) : d ≤ ‖diff (z r) i j‖ := by
    rcases hr.2.eq_or_lt with hru|hru
    · subst r
      have cont : ContinuousOn (fun x => ‖diff (z x) i j‖) (Icc 0 T) := by unfold diff; fun_prop
      apply ge_of_tendsto ((cont u hu.1).mono_left
        (show 𝓝[<] u ≤ 𝓝[Icc 0 T] u from nhdsWithin_le_of_mem
          (mem_of_superset (Ico_mem_nhdsLT h0) (Ico_subset_Icc_self.trans sub))))
      filter_upwards [Ico_mem_nhdsLT h0] with x hx
      exact (prev x hx i j hij).le
    exact (prev r ⟨hr.1,hru⟩ i j hij).le
  have eq := conservation h0.le hd (hz.mono sub) close
    (fun r hr => he r (sub (Ioo_subset_Icc_self hr)) (prev r ⟨hr.1.le,hr.2⟩))
  have good := safe_energy (z u) (fun i j hij => hd.trans_le (close u ⟨h0.le,le_rfl⟩ i j hij))
  unfold radius at good
  rw [eq] at good
  exact hu.2 good


theorem classical_on {T : ℝ} (ht : 0 ≤ T) (hn : 0 < (n:ℝ)) (x : State n)
    (hi : ∀ i j, i ≠ j → 0 < ‖diff x i j‖) :
    ∃ z : ℝ → State n, z 0 = x ∧ ContinuousOn z (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt z (rhs (z t)) t) ∧
      (∀ t ∈ Icc 0 T, energy (z t) = energy x ∧ z t ∈ safe (radius x)) ∧
      ContinuousOn (fun t => rhs (z t)) (Icc 0 T) := by
  have hd : 0 < radius x := div_pos (by positivity) (by linarith [en_nonneg x])
  obtain ⟨K,hK⟩ := rhs_lip hd hn
  obtain ⟨F,hF,hagree⟩ := hK.extend_finite_dimension
  let I := Icc (-1:ℝ) (T+1)
  have h0 : (0:ℝ) ∈ I := ⟨by norm_num,by linarith⟩
  have hi' (z : ℝ → State n) (hz : ContinuousOn z I) :=
    (hF.continuous.comp_continuousOn hz).integrableOn_Icc (μ:=volume)
  obtain ⟨z,hz,he⟩ := rough_integral_flow_exists h0 (NNReal.coe_nonneg _)
    (fun _ => F) hi' (fun _ _ x y => hF.norm_sub_le x y) x
  have init : z 0 = x := by simpa using he 0 h0
  have sub : Icc 0 T ⊆ I := Icc_subset_Icc (by norm_num) (by linarith)
  have cont : ContinuousOn (fun t => F (z t)) I := hF.continuous.comp_continuousOn hz
  have deriv (t) (h : t ∈ Icc 0 T) : HasDerivAt z (F (z t)) t := by
    have h' : t ∈ Ioo (-1:ℝ) (T+1) := ⟨by linarith [h.1],by linarith [h.2]⟩
    have d := intervalIntegral.integral_hasDerivAt_right
      ((cont.mono (uIcc_subset_Icc h0 (sub h))).intervalIntegrable)
      ((cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t h')
      (cont.continuousAt (Icc_mem_nhds h'.1 h'.2))
    apply (d.const_add x).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds h'.1 h'.2] with y hy
    exact he y hy
  have good : ∀ t ∈ Icc 0 T, z t ∈ safe (radius x) := by
    have h := no_exit ht (hz.mono sub) hn (by rw [init]; exact hi) (by
      intro t h hs
      rw [init] at hs
      rw [hagree hs]
      exact deriv t h)
    rwa [init] at h
  have hder (t) (h : t ∈ Icc 0 T) : HasDerivAt z (rhs (z t)) t := by
    rw [hagree (good t h)]
    exact deriv t h
  refine ⟨z,init,hz.mono sub,hder,?_,(cont.mono sub).congr (fun t h => hagree (good t h))⟩
  intro t h
  have sub' : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right h.2
  exact ⟨(conservation h.1 hd (hz.mono (sub'.trans sub))
    (fun r hr i j hij => (good r (sub' hr) i j hij).le)
    (fun r hr => hder r (sub' (Ioo_subset_Icc_self hr)))).trans (congrArg energy init),good t h⟩


theorem physical_exists {Ω : Type*} [MeasurableSpace Ω] {B : VlasovBackground}
    (S : CharacteristicSample B n Ω) (ω : Ω) (hn : 0 < n)
    (hi : ∀ i j, i ≠ j → (S.Z i ω).1 ≠ (S.Z j ω).1) {s : ℝ} (hs : s ∈ Icc 0 B.T) :
    ∃ P : GroupSystem n, IsPhysicalSystem B S ω s P := by
  let x : State n := fun i => S.Z i ω
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨z,init,hz,hd,good,cont⟩ := classical_on hs.1 hn' x
    (fun i j hij => norm_sub_pos_iff.mpr (hi i j hij))
  have integ (i : Fin n) (a : ℝ) (ha : a ∈ Icc 0 s) (b : ℝ) (hb : b ∈ Icc 0 s)
      (L : PhasePoint →L[ℝ] R3) :
      L (z b i) - L (z a i) = ∫ t in a..b, L (rhs (z t) i) := by
    have sub := uIcc_subset_Icc ha hb
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp (hd t (sub ht)) i)
    exact (L.continuous.comp_continuousOn ((continuous_apply i).comp_continuousOn (cont.mono sub))).intervalIntegrable
  have hd0 : 0 < radius x := div_pos (by positivity) (by linarith [en_nonneg x])
  let P : GroupSystem n := {
    t₀ := 0
    t₁ := s
    ht := hs.1
    N := n
    hN := hn'
    L₀ := 0
    hL₀ := le_rfl
    cls := fun _ => 0
    x := fun i t => (z t i).1
    v := fun i t => (z t i).2
    u := fun i t => (z t i).2
    g := fun _ _ => 0
    F := fun _ _ => 0
    B := fun _ _ => 0
    hx_cont := fun i => ((continuous_apply i).comp_continuousOn hz).fst
    hv_cont := fun i => ((continuous_apply i).comp_continuousOn hz).snd
    hx_int := fun i a ha b hb => integ i a ha b hb (ContinuousLinearMap.fst ℝ R3 R3)
    hv_eq := fun _ _ _ => (add_zero _).symm
    hsep := fun i j _ hij t ht => hd0.trans ((good t ht).2 i j hij)
    hF_int := fun _ => intervalIntegrable_const
    hB_int := fun _ => intervalIntegrable_const
    hF_lip := by intros; simp
    hu_int := by
      intro i a ha b hb
      refine (integ i a ha b hb (ContinuousLinearMap.snd ℝ R3 R3)).trans ?_
      congr 1
      funext t
      simp only [rhs,diff,add_zero,true_and]
      change (n:ℝ)⁻¹ • (∑ j, coulombK ((z t i).1 - (z t j).1)) = _
      congr 1
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro j hj h
      have : i = j := by simpa [hj] using h
      subst j
      simp [coulombK] }
  refine ⟨P,hs.1,hs.2,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl,?_,?_⟩
  · intro i; change (z 0 i).1 = _; rw [init]
  · intro i; change (z 0 i).2 = _; rw [init]


/-- One compatible solution on the whole forward half-line. -/
theorem global_classical (hn : 0 < (n:ℝ)) (x : State n)
    (hi : ∀ i j, i ≠ j → 0 < ‖diff x i j‖) :
    ∃ z : ℝ → State n, z 0 = x ∧ ContinuousOn z (Ici 0) ∧
      ContinuousOn (fun t => rhs (z t)) (Ici 0) ∧
      ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt z (rhs (z t)) (Ici 0) t ∧
        energy (z t) = energy x ∧ z t ∈ safe (radius x) := by
  have hd : 0 < radius x := div_pos (by positivity) (by linarith [en_nonneg x])
  obtain ⟨K,hK⟩ := rhs_lip hd hn
  choose u ini con der en _ using fun T : ℝ => classical_on (abs_nonneg T) hn x hi
  have eq (T U t : ℝ) (ht : 0 ≤ t) (hl : t ≤ |T|) (hr : t ≤ |U|) : u T t = u U t := by
    have l : Icc 0 t ⊆ Icc 0 |T| := Icc_subset_Icc_right hl
    have r : Icc 0 t ⊆ Icc 0 |U| := Icc_subset_Icc_right hr
    exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => rhs)
      (s:=fun _ => safe (radius x)) (fun _ _ => hK)
      ((con T).mono l) (fun _ h => (der T _ (l (Ico_subset_Icc_self h))).hasDerivWithinAt)
      (fun _ h => (en T _ (l (Ico_subset_Icc_self h))).2)
      ((con U).mono r) (fun _ h => (der U _ (r (Ico_subset_Icc_self h))).hasDerivWithinAt)
      (fun _ h => (en U _ (r (Ico_subset_Icc_self h))).2)
      ((ini T).trans (ini U).symm) ⟨ht,le_rfl⟩
  let z := fun t => u t t
  have good (t) (ht : t ∈ Ici (0:ℝ)) := en t t ⟨ht,le_abs_self _⟩
  have hder (t) (ht : t ∈ Ici (0:ℝ)) : HasDerivWithinAt z (rhs (z t)) (Ici 0) t := by
    have h : t < |t+1| := lt_of_lt_of_le (by linarith) (le_abs_self _)
    have e : z t = u (t+1) t := eq _ _ _ ht (le_abs_self _) h.le
    rw [e]
    apply (der (t+1) t ⟨ht,h.le⟩).hasDerivWithinAt.congr_of_eventuallyEq _ e
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr he
    exact eq r (t+1) r hr (le_abs_self _) (le_of_lt he)
  have hc : ContinuousOn z (Ici 0) := fun t ht => (hder t ht).continuousWithinAt
  exact ⟨z,ini 0,hc,hK.continuousOn.comp hc (fun t h => (good t h).2),
    fun t h => ⟨hder t h,good t h⟩⟩
end
end CoulombR3.Section2.Particles

