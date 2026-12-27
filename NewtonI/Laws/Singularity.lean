import NewtonI.Laws.Paths

/-!
# Newton-I, Proposition p:tv, path singularity

Use the Borel test “this is the characteristic with this initial value”.
This avoids giving an arbitrary continuous path a derivative. Acceptance of
a surviving path forces equality of the two right accelerations at zero.
For fixed values of the other phases, this equality fixes the position of
any one other label. A failed path never passes the test.
-/
open MeasureTheory Set Filter Function
open scoped ENNReal Classical
open CoulombR3.Section1
namespace NewtonI
open Particles
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000
variable {n k : ℕ}

theorem injective_K : Injective coulombK := by
  intro x y h
  have hnorm := congrArg norm h
  rw [norm_coulombK,norm_coulombK,inv_inj,sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hnorm
  by_cases h0 : ‖y‖ = 0
  · rw [norm_eq_zero.mp (hnorm.trans h0),norm_eq_zero.mp h0]
  rw [coulombK,coulombK,hnorm] at h
  exact (smul_right_inj (inv_ne_zero (pow_ne_zero 3 h0))).mp h

theorem Particles.measurable_acc (i : Fin n) : Measurable (fun x : State n => acc x i) := by
  unfold acc
  have hm (j : Fin n) : Measurable (fun x : State n => (x j).1) :=
    (measurable_pi_apply j).fst
  exact (((measurable_const (a:=(n:ℝ)⁻¹))).smul (Finset.measurable_fun_sum _ fun j _ =>
    measurable_coulombK.comp ((hm i).sub (hm j)))).neg

theorem VP.Picard.Initial.no_atom_acc (I : Datum) {i j : Fin n} (hne : i ≠ j)
    {F : R3 → R3} (hf : Measurable F) :
    I.iid n {x | acc x i = F (x i).1} = 0 := by
  refine I.iid_section_null j (measurableSet_eq_fun (measurable_acc i)
    (hf.comp (measurable_pi_apply i).fst)) ?_
  intro x hx y hy he
  change acc x i = F (x i).1 at hx
  change acc y i = F (y i).1 at hy
  have hi := he i hne
  rw [hi,← hy] at hx
  have hn : 0 < n := i.pos
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [acc,acc,neg_inj,smul_right_inj (inv_ne_zero hn'),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add Finset.univ (fun r => coulombK (diff y i r))
      (Finset.mem_univ j)] at hx
  have eq : (∑ r ∈ Finset.univ.erase j, coulombK (diff x i r)) =
      ∑ r ∈ Finset.univ.erase j, coulombK (diff y i r) := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    change coulombK ((x i).1-(x r).1) = coulombK ((y i).1-(y r).1)
    rw [hi,he r (Finset.mem_erase.mp hr).1]
  rw [eq,add_right_inj] at hx
  have hh := injective_K hx
  change (x i).1 - (x j).1 = (y i).1 - (y j).1 at hh
  rw [hi,sub_right_inj] at hh
  exact hh

namespace NewtonBackground
variable (B : NewtonBackground)

def test : Set (Killed (Path B.T)) :=
  {p | Sum.elim (fun z : Path B.T =>
    z = B.path (euclidean.symm (z ⟨0,le_rfl,B.hT.le⟩))) (fun _ => False) p}

lemma test_measurable : MeasurableSet B.test := by
  rw [measurableSet_sum_iff]
  refine ⟨measurableSet_eq_fun measurable_id (B.path_measurable.comp
    (euclidean.symm.continuous.measurable.comp
      (ContinuousMap.evalCLM ℝ (M:=Phase) (⟨0,le_rfl,B.hT.le⟩ : Icc 0 B.T)).continuous.measurable)),
    ?_⟩
  exact MeasurableSet.empty

theorem reference_test (i : Fin k) :
    B.referenceLaw k {p | p i ∈ B.test} = 1 := by
  change product (live B.pathMeasure) k ((fun p => p i) ⁻¹' B.test) = 1
  rw [(product_eval (live B.pathMeasure) i).measure_preimage B.test_measurable.nullMeasurableSet,
      live, Measure.map_apply measurable_inl B.test_measurable, pathMeasure,
      Measure.map_apply B.path_measurable (measurable_inl B.test_measurable)]
  have h : B.path ⁻¹' (Sum.inl ⁻¹' B.test) = univ := by
    apply eq_univ_of_forall
    intro z
    change B.path z = B.path (euclidean.symm (B.path z ⟨0,le_rfl,B.hT.le⟩))
    rw [B.path_initial]
  have := B.hf_prob 0 ⟨le_rfl,B.hT.le⟩
  rw [h,measure_univ]

lemma vel_right (z : PhasePoint) :
    HasDerivWithinAt (fun t => (B.Φ t z).2) (B.E 0 z.1) (Icc 0 B.T) 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩
  have : Fact ((0:ℝ) ∈ Icc 0 B.T) := ⟨h0⟩
  have hc : ContinuousOn (fun t => B.E t (B.Φ t z).1) (Icc 0 B.T) :=
    B.hE_cont.comp (continuousOn_id.prodMk (B.hΦ_cont_pos z)) (fun _ h => ⟨h,trivial⟩)
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (a:=0) (s:=Icc 0 B.T)
    (hc.mono (uIcc_subset_Icc h0 h0) |>.intervalIntegrable)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 0) (hc 0 h0)
  rw [B.Phi_zero] at hd
  exact (hd.add_const z.2).congr
    (fun t ht => sub_eq_iff_eq_add.mp (B.hΦ_ode_vel t ht z))
    (sub_eq_iff_eq_add.mp (B.hΦ_ode_vel 0 h0 z))

theorem force_eq (hn : 0 < n) (i : Fin n) {x : State n} (hx : x ∈ domain B.T)
    (h : Sum.inl (Particles.path hn B.T i x) ∈ B.test) : acc x i = B.E 0 (x i).1 := by
  obtain ⟨z,hz⟩ := hx
  have hx' : x ∈ domain B.T := ⟨z,hz⟩
  have h0 : (0:ℝ) ∈ Icc 0 B.T := ⟨le_rfl,B.hT.le⟩
  change Particles.path hn B.T i x =
    B.path (euclidean.symm (Particles.path hn B.T i x ⟨0,h0⟩)) at h
  rw [path_eval hn i hx',hz.evolve_eq hn h0,hz.initial,ContinuousLinearEquiv.symm_apply_apply] at h
  have eq (t : ℝ) (ht : t ∈ Icc 0 B.T) : z t i = B.Φ t (x i) := by
    have he := DFunLike.congr_fun h ⟨t,ht⟩
    rw [path_eval hn i hx',hz.evolve_eq hn ht] at he
    exact euclidean.injective he
  have hd : HasDerivAt (fun t => (z t i).2) (acc (z 0) i) 0 :=
    (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.mp (hz.deriv _ h0) i)
  rw [hz.initial] at hd
  have hr : HasDerivWithinAt (fun t => (z t i).2) (B.E 0 (x i).1) (Icc 0 B.T) 0 :=
    (B.vel_right (x i)).congr (fun t ht => congrArg Prod.snd (eq t ht))
      (congrArg Prod.snd (eq 0 h0))
  have hu := uniqueDiffOn_Icc B.hT 0 h0
  exact (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hr.derivWithin hu)

end NewtonBackground

namespace VP.Picard.Initial
variable (I : Initial)

/-- The finite-N path TV assertion of Theorem A(ii), without a good-event input. -/
theorem path_tv_one {T : ℝ} (ht : 0 < T) (hT : T ≤ I.T₀) (hn : 2 ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    tv (I.pathLaw (by omega) ht.le hkn) ((I.ref ht hT).referenceLaw k) = 1 := by
  let B := I.ref ht hT
  have hn' : 0 < n := by omega
  let i : Fin k := ⟨0,hk⟩
  let j : Fin n := ⟨1,hn⟩
  have hne : i.castLE hkn ≠ j := by intro he; exact Nat.zero_ne_one (congrArg Fin.val he)
  let A := {p : Fin k → Killed (Path B.T) | p i ∈ B.test}
  have hm : MeasurableSet A := measurable_pi_apply i B.test_measurable
  refine @tv_of_singular (Fin k → Killed (Path T)) _ (I.pathLaw hn' ht.le hkn)
    (B.referenceLaw k) (I.prob_pathLaw hn' ht.le hkn)
    (B.referenceLaw_prob k) A hm ?_ (B.reference_test i)
  rw [pathLaw,Measure.map_apply (measurable_observe hn' ht.le (paths_measurable hn' ht.le) hkn) hm]
  have he : Continuous (B.E 0) :=
    continuousOn_univ.mp (B.hE_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ _ => ⟨⟨le_rfl,B.hT.le⟩,trivial⟩))
  refine measure_mono_null ?_ (I.no_atom_acc hne he.measurable)
  intro x hx
  change observe T (paths hn' T) hkn x i ∈ B.test at hx
  by_cases h : x ∈ domain T
  · rw [observe,ite_eq_left h] at hx
    exact B.force_eq hn' _ h hx
  · rw [observe,ite_eq_right h] at hx
    exact False.elim hx

end VP.Picard.Initial
end
end NewtonI
