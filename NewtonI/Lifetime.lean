import NewtonI.Particles
/-! Regular prefixes of (A). The local Lipschitz extensions in this file are
used only up to exit from their domains of agreement. No bound on energy
from below and no global existence assumption is used. -/
open MeasureTheory Metric Set Filter Function
open scoped Topology NNReal ENNReal
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Particles
noncomputable section
set_option maxHeartbeats 900000

variable {n : ℕ} {T U d : ℝ} {x y : State n} {z w : ℝ → State n}

lemma safe_mono {a b : ℝ} (h : a ≤ b) : safe (n:=n) b ⊆ safe a :=
  fun _ hx i j hij => h.trans_lt (hx i j hij)

lemma compact_apart {s : Set (State n)} (hs : IsCompact s) (h : s ⊆ safe 0) :
    ∃ d : ℝ, 0 < d ∧ s ⊆ safe d := by
  rcases s.eq_empty_or_nonempty with he | hn
  · exact ⟨1,one_pos,he ▸ empty_subset _⟩
  have e : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i j : Fin n, i ≠ j → ∀ p ∈ s, d < ‖diff p i j‖ := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hne => (hne hij).elim)
    obtain ⟨p,hp,hmin⟩ := hs.exists_isMinOn hn
      (show ContinuousOn (fun q => ‖diff q i j‖) s by
        unfold diff CoulombR3.Section2.Particles.diff; fun_prop)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h hp i j hij))] with d hd
    exact fun _ q hq => (show d < ‖diff p i j‖ from hd).trans_le (hmin hq)
  obtain ⟨d,hd,he⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and e).exists
  exact ⟨d,hd,fun p hp i j hij => he i j hij p hp⟩

theorem Regular.uniform (h : Regular x T z) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc 0 T, z t ∈ safe d := by
  obtain ⟨d,hd,e⟩ := compact_apart (isCompact_Icc.image_of_continuousOn h.cont)
    (image_subset_iff.mpr h.apart)
  exact ⟨d,hd,fun t ht => e (mem_image_of_mem _ ht)⟩

theorem Regular.rhs_cont (h : Regular x T z) (hn : 0 < n) :
    ContinuousOn (fun t => rhs (z t)) (Icc 0 T) := by
  obtain ⟨d,hd,hz⟩ := h.uniform
  obtain ⟨K,hK⟩ := rhs_lip hd (show 0 < (n:ℝ) from by exact_mod_cast hn)
  exact hK.continuousOn.comp h.cont hz

theorem Regular.common (h : Regular x T z) (g : Regular y T w) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc 0 T, z t ∈ safe d ∧ w t ∈ safe d := by
  obtain ⟨a,ha,hz⟩ := h.uniform
  obtain ⟨b,hb,hw⟩ := g.uniform
  exact ⟨min a b,lt_min ha hb,fun t ht =>
    ⟨safe_mono (min_le_left ..) (hz t ht),safe_mono (min_le_right ..) (hw t ht)⟩⟩

theorem Regular.unique (h : Regular x T z) (g : Regular x T w) (hn : 0 < n) :
    EqOn z w (Icc 0 T) := by
  obtain ⟨d,hd,hs⟩ := h.common g
  obtain ⟨K,hK⟩ := rhs_lip hd (show 0 < (n:ℝ) from by exact_mod_cast hn)
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => rhs) (s:=fun _ => safe d)
    (fun _ _ => hK) h.cont
    (fun t ht => (h.deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hs t (Ico_subset_Icc_self ht)).1) g.cont
    (fun t ht => (g.deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hs t (Ico_subset_Icc_self ht)).2) (h.initial.trans g.initial.symm)

theorem Regular.injective (h : Regular x T z) (g : Regular y T w)
    (hn : 0 < n) (ht : 0 ≤ T) (he : z T = w T) : x = y := by
  obtain ⟨d,hd,hs⟩ := h.common g
  obtain ⟨K,hK⟩ := rhs_lip hd (show 0 < (n:ℝ) from by exact_mod_cast hn)
  have e := ODE_solution_unique_of_mem_Icc_left (a:=0) (v:=fun _ => rhs) (s:=fun _ => safe d)
    (fun _ _ => hK) h.cont
    (fun t ht => (h.deriv t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hs t (Ioc_subset_Icc_self ht)).1) g.cont
    (fun t ht => (g.deriv t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => (hs t (Ioc_subset_Icc_self ht)).2) he
  exact h.initial.symm.trans ((e ⟨le_rfl,ht⟩).trans g.initial)

/-- All initial points whose trajectory can be followed through T. -/
def domain (T : ℝ) : Set (State n) := {x | ∃ z, Regular x T z}

theorem domain_anti (h : U ≤ T) : domain (n:=n) T ⊆ domain U := by
  rintro x ⟨z,hz⟩
  exact ⟨z,hz.mono h⟩

/-- An auxiliary global solution for a fixed Lipschitz extension on a
compact interval. It coincides with the unmodified solution on safe prefixes. -/
structure Chart (n : ℕ) (T d : ℝ) where
  field : State n → State n
  K : ℝ≥0
  lip : LipschitzWith K field
  agree : EqOn field rhs (safe d)
  traj : State n → ℝ → State n
  initial : ∀ x, traj x 0 = x
  deriv : ∀ x, ∀ t ∈ Icc 0 (T+1), HasDerivAt (traj x) (field (traj x t)) t
  stable : ∀ x y, ∀ t ∈ Icc 0 (T+1),
    ‖traj x t - traj y t‖ ≤ ‖x-y‖ * Real.exp (K * (T+1))

theorem chart_exists (hn : 0 < n) (ht : 0 ≤ T) (hd : 0 < d) :
    Nonempty (Chart n T d) := by
  obtain ⟨K,hK⟩ := rhs_lip hd (show 0 < (n:ℝ) from by exact_mod_cast hn)
  obtain ⟨F,hF,he⟩ := hK.extend_finite_dimension
  let J := Icc (-1:ℝ) (T+2)
  have h0 : (0:ℝ) ∈ J := ⟨by norm_num,by linarith⟩
  have sub : Icc 0 (T+1) ⊆ J := Icc_subset_Icc (by norm_num) (by linarith)
  have hi (u : ℝ → State n) (hu : ContinuousOn u J) :
      IntegrableOn (fun t => F (u t)) J := (hF.continuous.comp_continuousOn hu).integrableOn_Icc
  let S := RoughIntegralFlow.construct h0 (NNReal.coe_nonneg _)
    (fun _ => F) hi (fun _ _ p q => hF.norm_sub_le p q)
  refine ⟨⟨F,_,hF,he.symm,S.atPhase,S.initial h0,?_,?_⟩⟩
  · intro x t h
    have h' : t ∈ Ioo (-1:ℝ) (T+2) := ⟨by linarith [h.1],by linarith [h.2]⟩
    have hc : ContinuousOn (fun t => F (S.atPhase x t)) J :=
      hF.continuous.comp_continuousOn (S.continuousOn x)
    have hder := intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (uIcc_subset_Icc h0 (sub h))).intervalIntegrable)
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t h')
      (hc.continuousAt (Icc_mem_nhds h'.1 h'.2))
    apply (hder.const_add x).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds h'.1 h'.2] with t ht using S.equation x t ht
  · intro x y t h
    refine (S.phase_lipschitz h0 (NNReal.coe_nonneg _) hi
      (fun _ _ p q => hF.norm_sub_le p q) x y t (sub h)).trans ?_
    rw [sub_zero,abs_of_nonneg h.1]
    gcongr
    exact h.2

namespace Chart
variable (C : Chart n T d)

theorem cont (x : State n) : ContinuousOn (C.traj x) (Icc 0 (T+1)) :=
  fun _ h => (C.deriv x _ h).continuousAt.continuousWithinAt

theorem coincide (h : Regular x T z) (hs : ∀ t ∈ Icc 0 T, z t ∈ safe d) :
    EqOn (C.traj x) z (Icc 0 T) := by
  have sub : Icc 0 T ⊆ Icc 0 (T+1) := Icc_subset_Icc_right (by linarith)
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => C.field) (s:=fun _ => univ)
    (fun _ _ => C.lip.lipschitzOnWith) ((C.cont x).mono sub)
    (fun t ht => (C.deriv x t (sub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun _ _ => trivial) h.cont (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      rw [C.agree (hs t ht')]
      exact (h.deriv t ht').hasDerivWithinAt)
    (fun _ _ => trivial) ((C.initial x).trans h.initial.symm)

theorem regular (hd : 0 < d) (hu : U ≤ T+1) (hs : ∀ t ∈ Icc 0 U, C.traj x t ∈ safe d) :
    Regular x U (C.traj x) := by
  refine ⟨C.initial x,?_,fun t ht => safe_mono hd.le (hs t ht)⟩
  intro t ht
  rw [← C.agree (hs t ht)]
  exact C.deriv x t (Icc_subset_Icc_right hu ht)

theorem extend (ht : 0 ≤ T) (hd : 0 < d) (hs : ∀ t ∈ Icc 0 T, C.traj x t ∈ safe d) :
    ∃ U : ℝ, T < U ∧ Regular x U (C.traj x) := by
  have hT := hs T ⟨ht,le_rfl⟩
  have hc := (C.deriv x T ⟨ht,by linarith⟩).continuousAt
  obtain ⟨b,hb,hb'⟩ := exists_Ico_subset_of_mem_nhds
    (hc.preimage_mem_nhds ((open_safe d).mem_nhds hT)) (exists_gt T)
  obtain ⟨U,hu,hu'⟩ := exists_between (lt_min hb (by linarith : T < T+1))
  refine ⟨U,hu,C.regular hd (lt_min_iff.mp hu').2.le ?_⟩
  intro t h
  rcases le_total t T with e|e
  · exact hs t ⟨h.1,e⟩
  exact hb' ⟨e,h.2.trans_lt (lt_min_iff.mp hu').1⟩

end Chart
end
end NewtonI.Particles
