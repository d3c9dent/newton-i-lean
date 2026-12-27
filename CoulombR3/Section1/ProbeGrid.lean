import CoulombR3.Section1.ProbeSingle
import CoulombR3.Section1.ProbeMeasurable

/-!
# Section 1.3, Step 1: the hitting-probability estimate `(eq:grid)`

This file formalizes the hitting-probability estimate `(eq:grid)` from Step 1 of the proof of
Proposition `p:test` of *The mean-field limit for the three-dimensional Coulomb system with
independent initial data*.

The estimate is proved for an arbitrary fixed probe member `(TG, i)` at scale `R`, a fixed
characteristic index `j`, an arbitrary closed interval `[a,b] ⊆ [0,s]` of length `≤ 2h`, and
an arbitrary scale `Q ∈ (0,1]` satisfying `R (log N)^2 ≤ Q`:
\[
  \mathbb{P}\{\exists t\in[a,b]: Q/2 < b(t) \leq Q,\ r(t) \leq p\}
    \leq C (1 + Q^{-1} + hQ/p) Q^3 p^3 .
\]
No dyadicity of `Q` and no lower bound on `p` is needed.

The proof follows the paper:

* `exists_grid_partition` produces a partition of `[a,b]` whose subintervals have length at most
  `min(Q,p/Q)` and on which `∫ ‖u_i'‖ ≤ Q`; the number of pieces is
  `O(1 + Q^{-1} + (b-a)/(min(Q,p/Q))) = O(1 + Q^{-1} + hQ/p)`.
* On a subinterval containing a hit, `Y`'s bounded acceleration, the perturbation bound
  `|g_i| ≤ R L^2`, and the uniform speed bound (used when `Q=1`) keep the relative speed
  `O(Q)` throughout; hence at the left endpoint the relative velocity is `O(Q)` and the
  distance is `O(p)`.
* The probability of the left-endpoint event is controlled by the bounded density of
  `(Y_j(t), U_j(t))` (`law_at_time` and `phaseDensity_apply_le`) and the volume of a product
  of balls.  Summing over the deterministic partition finishes the proof.
-/

open scoped BigOperators Classical
open MeasureTheory ProbabilityTheory Set

namespace CoulombR3
namespace Section1

/-! ### The deterministic partition -/

/-- **Grid partition lemma.**  Let `w ≥ 0` be integrable on `[a,b]` with `∫_a^b w ≤ M`.
For any `L,Q > 0` there is a partition `a = s 0 ≤ s 1 ≤ ⋯ ≤ s m = b` such that every
subinterval has length at most `L` and `w`-integral at most `Q`, and
`m ≤ 2 + (b-a)/L + M/Q`. -/
lemma exists_grid_partition {a b L Q M : ℝ} (hab : a ≤ b) (hL : 0 < L) (hQ : 0 < Q)
    (hM : 0 ≤ M) {w : ℝ → ℝ} (hw_int : IntervalIntegrable w volume a b)
    (hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hwM : ∫ t in a..b, w t ≤ M) :
    ∃ (m : ℕ) (s : Fin (m + 1) → ℝ),
      1 ≤ m ∧ s 0 = a ∧ s (Fin.last m) = b ∧
      (∀ r : Fin m, s r.castSucc ≤ s r.succ) ∧
      (∀ r : Fin m, s r.succ - s r.castSucc ≤ L) ∧
      (∀ r : Fin m, ∫ t in s r.castSucc..s r.succ, w t ≤ Q) ∧
      (m : ℝ) ≤ 2 + (b - a) / L + M / Q := by
  -- `w` is integrable on the closed interval.
  have hwIcc : IntegrableOn w (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hw_int
  -- The primitive `t ↦ ∫_a^t w`.
  have hprim_cont : ContinuousOn (fun t => ∫ u in a..t, w u) (Icc a b) := by
    have hwIcc' : IntegrableOn w (uIcc a b) volume := by rwa [uIcc_of_le hab]
    have h := intervalIntegral.continuousOn_primitive_interval (f := w) (a := a) (b := b) hwIcc'
    simpa [uIcc_of_le hab] using h
  let Mtot : ℝ := (b - a) / L + M / Q
  have hMtot_nn : 0 ≤ Mtot := by
    have h1 : 0 ≤ (b - a) / L := div_nonneg (sub_nonneg.mpr hab) hL.le
    have h2 : 0 ≤ M / Q := div_nonneg hM hQ.le
    exact add_nonneg h1 h2
  let Ψ : ℝ → ℝ := fun t => (t - a) / L + (∫ u in a..t, w u) / Q
  have hcont : ContinuousOn Ψ (Icc a b) := by
    have hlin : ContinuousOn (fun t : ℝ => (t - a) / L) (Icc a b) :=
      (continuousOn_id.sub continuousOn_const).div_const L
    have hpr : ContinuousOn (fun t : ℝ => (∫ u in a..t, w u) / Q) (Icc a b) :=
      hprim_cont.div_const Q
    exact hlin.add hpr
  -- A difference formula for `Ψ` on `[a,b]`.
  have hdiff : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      Ψ y - Ψ x = (y - x) / L + (∫ u in x..y, w u) / Q := by
    intro x hx y hy hxy
    have h_int_ax : IntervalIntegrable w volume a x :=
      hw_int.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le hab]
        exact Icc_subset_Icc le_rfl hx.2)
    have h_int_xy : IntervalIntegrable w volume x y :=
      hw_int.mono_set (by
        rw [uIcc_of_le hxy, uIcc_of_le hab]
        exact Icc_subset_Icc hx.1 hy.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h_int_ax h_int_xy
    unfold Ψ
    rw [← hadd]
    ring
  have hmono : MonotoneOn Ψ (Icc a b) := by
    intro x hx y hy hxy
    have hd := hdiff x hx y hy hxy
    have h1 : 0 ≤ (y - x) / L := div_nonneg (sub_nonneg.mpr hxy) hL.le
    have h2 : 0 ≤ ∫ u in x..y, w u :=
      intervalIntegral.integral_nonneg hxy (fun u hu =>
        hw_nonneg u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩)
    have hd' : Ψ y - Ψ x = (y - x) / L + (∫ u in x..y, w u) / Q := hd
    have h3 : 0 ≤ (∫ u in x..y, w u) / Q := div_nonneg h2 hQ.le
    linarith
  have h0 : Ψ a = 0 := by
    simp [Ψ]
  have hb : Ψ b ≤ Mtot := by
    have h1 : (∫ u in a..b, w u) / Q ≤ M / Q :=
      div_le_div_of_nonneg_right hwM hQ.le
    unfold Ψ Mtot
    linarith
  obtain ⟨s, hs0, hslast, hsmono, hsstep⟩ :=
    exists_monotone_partition hab hcont hmono h0 hb
  -- `s` is monotone as a function on `Fin (m+1)`.
  let m : ℕ := Nat.floor (max Mtot 0) + 1
  have hfull_mono : Monotone s := by
    rw [Fin.monotone_iff_le_succ]
    exact hsmono
  have hs_mem : ∀ i : Fin (m + 1), s i ∈ Icc a b := by
    intro i
    constructor
    · have h := hfull_mono (Fin.zero_le i)
      simpa [m, hs0] using h
    · have h := hfull_mono (Fin.le_last i)
      simpa [m, hslast] using h
  refine ⟨m, s, ?_, hs0, hslast, hsmono, ?_, ?_, ?_⟩
  · simp [m]
  · -- Length bound.
    intro r
    have hxy : s r.castSucc ≤ s r.succ := hsmono r
    have hd := hdiff (s r.castSucc) (hs_mem r.castSucc) (s r.succ) (hs_mem r.succ) hxy
    have hI : 0 ≤ ∫ u in s r.castSucc..s r.succ, w u :=
      intervalIntegral.integral_nonneg hxy (fun u hu =>
        hw_nonneg u ⟨(hs_mem r.castSucc).1.trans hu.1, hu.2.trans (hs_mem r.succ).2⟩)
    have hstep := hsstep r
    have hd' : Ψ (s r.succ) - Ψ (s r.castSucc) =
        (s r.succ - s r.castSucc) / L + (∫ u in s r.castSucc..s r.succ, w u) / Q := hd
    have hIq : 0 ≤ (∫ u in s r.castSucc..s r.succ, w u) / Q := div_nonneg hI hQ.le
    have hlen : (s r.succ - s r.castSucc) / L ≤ 1 := by linarith
    rw [div_le_one hL] at hlen
    exact hlen
  · -- Integral bound.
    intro r
    have hxy : s r.castSucc ≤ s r.succ := hsmono r
    have hd := hdiff (s r.castSucc) (hs_mem r.castSucc) (s r.succ) (hs_mem r.succ) hxy
    have hstep := hsstep r
    have hdt : 0 ≤ (s r.succ - s r.castSucc) / L :=
      div_nonneg (sub_nonneg.mpr hxy) hL.le
    have hd' : Ψ (s r.succ) - Ψ (s r.castSucc) =
        (s r.succ - s r.castSucc) / L + (∫ u in s r.castSucc..s r.succ, w u) / Q := hd
    have hq : (∫ u in s r.castSucc..s r.succ, w u) / Q ≤ 1 := by linarith
    rw [div_le_one hQ] at hq
    exact hq
  · -- Count bound.
    have hslack : (m : ℝ) ≤ Mtot + 1 := by
      have hmax : max Mtot 0 = Mtot := max_eq_left hMtot_nn
      have hfloor : (Nat.floor (max Mtot 0) : ℝ) ≤ Mtot := by
        have h := Nat.floor_le (le_max_right (α := ℝ) Mtot 0)
        linarith [h, hmax]
      have h1 : (m : ℝ) = (Nat.floor (max Mtot 0) : ℝ) + 1 := by
        simp [m]
      rw [h1]
      linarith
    have h1 : 0 ≤ (b - a) / L := div_nonneg (sub_nonneg.mpr hab) hL.le
    unfold Mtot at hslack
    linarith


/-! ### Covering `[a,b]` by the pieces of a monotone partition -/

/-- Any point of `[a,b]` lies in one of the pieces of a monotone partition with endpoints
`s 0 = a` and `s (last m) = b`. -/
lemma exists_piece_of_partition {m : ℕ} (hm : 1 ≤ m) {s : Fin (m + 1) → ℝ} {a b t : ℝ}
    (hs0 : s 0 = a) (hslast : s (Fin.last m) = b)
    (ht : t ∈ Icc a b) :
    ∃ r : Fin m, t ∈ Icc (s r.castSucc) (s r.succ) := by
  classical
  have hlast : ∃ r : Fin m, t ≤ s r.succ := by
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by
      ext
      simp
      omega
    rw [hsucc, hslast]
    exact ht.2
  let r0 : Fin m := Fin.find (fun r : Fin m => t ≤ s r.succ) hlast
  have hr0 : t ≤ s r0.succ := Fin.find_spec hlast
  have hleft : s r0.castSucc ≤ t := by
    by_cases hzero : r0.val = 0
    · have hr0eq : r0.castSucc = (0 : Fin (m + 1)) := by
        ext
        simp [hzero]
      rw [hr0eq, hs0]
      exact ht.1
    · have hpos : 0 < r0.val := Nat.pos_of_ne_zero hzero
      let j : Fin m := ⟨r0.val - 1, by omega⟩
      have hjlt : j < r0 := by
        rw [Fin.lt_def]
        simp [j]
        omega
      have hnot : ¬ (t ≤ s j.succ) := Fin.find_min hlast hjlt
      have hjs : j.succ = r0.castSucc := by
        ext
        simp [j]
        omega
      have hlt : s r0.castSucc < t := by
        rw [← hjs]
        exact lt_of_not_ge hnot
      exact hlt.le
  exact ⟨r0, hleft, hr0⟩

/-! ### Integral equations for the characteristic paths -/

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `Y_j(b) - Y_j(a) = ∫_a^b U_j` for arbitrary `a,b ∈ [0,T]`. -/
lemma characteristic_Y_sub (S : CharacteristicSample B N Ω) (j : Fin N) (ω : Ω)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) B.T) (hb : b ∈ Icc (0 : ℝ) B.T) :
    S.Y j b ω - S.Y j a ω = ∫ t in a..b, S.U j t ω := by
  have hYa : S.Y j a ω - (S.Z j ω).1 = ∫ t in (0 : ℝ)..a, S.U j t ω := S.Y_sub j ω ha
  have hYb : S.Y j b ω - (S.Z j ω).1 = ∫ t in (0 : ℝ)..b, S.U j t ω := S.Y_sub j ω hb
  have hU_cont : ContinuousOn (fun t => S.U j t ω) (Icc (0 : ℝ) B.T) := S.continuousOn_U j ω
  have hint_a : IntervalIntegrable (fun t => S.U j t ω) volume (0 : ℝ) a :=
    ContinuousOn.intervalIntegrable_of_Icc ha.1
      (hU_cont.mono (Icc_subset_Icc le_rfl ha.2))
  have hint_b : IntervalIntegrable (fun t => S.U j t ω) volume (0 : ℝ) b :=
    ContinuousOn.intervalIntegrable_of_Icc hb.1
      (hU_cont.mono (Icc_subset_Icc le_rfl hb.2))
  calc
    S.Y j b ω - S.Y j a ω =
        (S.Y j b ω - (S.Z j ω).1) - (S.Y j a ω - (S.Z j ω).1) := by abel
    _ = (∫ t in (0 : ℝ)..b, S.U j t ω) - (∫ t in (0 : ℝ)..a, S.U j t ω) := by rw [hYb, hYa]
    _ = ∫ t in a..b, S.U j t ω :=
      intervalIntegral.integral_interval_sub_left hint_b hint_a

/-- `t ↦ E(t, Y_j(t))` is continuous on `[0,T]`. -/
lemma continuousOn_E_characteristic (S : CharacteristicSample B N Ω) (j : Fin N) (ω : Ω) :
    ContinuousOn (fun t => B.E t (S.Y j t ω)) (Icc (0 : ℝ) B.T) := by
  have hmap : ContinuousOn (fun t => (t, S.Y j t ω)) (Icc (0 : ℝ) B.T) :=
    continuousOn_id.prodMk (S.continuousOn_Y j ω)
  have hmaps : MapsTo (fun t => (t, S.Y j t ω)) (Icc (0 : ℝ) B.T)
      (Icc (0 : ℝ) B.T ×ˢ (Set.univ : Set R3)) := by
    intro t ht
    exact ⟨ht, Set.mem_univ _⟩
  simpa [Function.comp_def, Function.uncurry] using B.hE_cont.comp' hmap hmaps

/-- `U_j(b) - U_j(a) = ∫_a^b E(t, Y_j(t))` for arbitrary `a,b ∈ [0,T]`. -/
lemma characteristic_U_sub (S : CharacteristicSample B N Ω) (j : Fin N) (ω : Ω)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) B.T) (hb : b ∈ Icc (0 : ℝ) B.T) :
    S.U j b ω - S.U j a ω = ∫ t in a..b, B.E t (S.Y j t ω) := by
  have hUa := S.U_sub j ω ha
  have hUb := S.U_sub j ω hb
  have hE_cont : ContinuousOn (fun t => B.E t (S.Y j t ω)) (Icc (0 : ℝ) B.T) :=
    continuousOn_E_characteristic S j ω
  have hint_a : IntervalIntegrable (fun t => B.E t (S.Y j t ω)) volume (0 : ℝ) a :=
    ContinuousOn.intervalIntegrable_of_Icc ha.1
      (hE_cont.mono (Icc_subset_Icc le_rfl ha.2))
  have hint_b : IntervalIntegrable (fun t => B.E t (S.Y j t ω)) volume (0 : ℝ) b :=
    ContinuousOn.intervalIntegrable_of_Icc hb.1
      (hE_cont.mono (Icc_subset_Icc le_rfl hb.2))
  calc
    S.U j b ω - S.U j a ω =
        (S.U j b ω - (S.Z j ω).2) - (S.U j a ω - (S.Z j ω).2) := by abel
    _ = (∫ t in (0 : ℝ)..b, B.E t (S.Y j t ω)) -
          (∫ t in (0 : ℝ)..a, B.E t (S.Y j t ω)) := by rw [hUb, hUa]
    _ = ∫ t in a..b, B.E t (S.Y j t ω) :=
      intervalIntegral.integral_interval_sub_left hint_b hint_a

/-- The initial phase point of a fixed characteristic lies in the compact support with
probability one. -/
lemma measure_support_compl_zero (S : CharacteristicSample B N Ω) (j : Fin N) :
    S.P {ω : Ω | ¬ (‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)} = 0 := by
  let B0 : Set PhasePoint := {z | ‖z.1‖ + ‖z.2‖ ≤ B.C0}
  have hf_meas : Measurable (fun z : PhasePoint => ‖z.1‖ + ‖z.2‖) :=
    measurable_fst.norm.add measurable_snd.norm
  have hB0_meas : MeasurableSet B0 :=
    measurableSet_le hf_meas measurable_const
  have hpre : {ω : Ω | ¬ (‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)} =
      (S.Z j) ⁻¹' B0ᶜ := rfl
  rw [hpre, ← Measure.map_apply (S.hZ_meas j) hB0_meas.compl, S.hZ_law j]
  have h0t : (0 : ℝ) ∈ Icc (0 : ℝ) B.T := ⟨le_rfl, B.hT.le⟩
  have hzero : ∀ z ∈ B0ᶜ, B.f 0 z = 0 := by
    intro z hz
    by_contra hne
    exact hz (B.hf_support 0 h0t z hne)
  rw [phaseDensity, withDensity_apply _ hB0_meas.compl]
  have hcongr : ∫⁻ z in B0ᶜ, ENNReal.ofReal (B.f 0 z) = ∫⁻ z in B0ᶜ, (0 : ENNReal) := by
    refine setLIntegral_congr_fun hB0_meas.compl ?_
    intro z hz
    simp [hzero z hz]
  rw [hcongr, lintegral_zero]


/-! ### The deterministic left-endpoint implication -/

set_option maxHeartbeats 800000 in
/-- **Deterministic step.**  Suppose on a subinterval `[α,β]` we have
`β-α ≤ min(Q,p/Q)`, `∫_α^β ‖u_i'‖ ≤ Q`, `Q ≤ 1`, `R L² ≤ Q`, and a hit at `tstar ∈ [α,β]`
with `b(tstar) ≤ Q` and `r(tstar) ≤ p`.  Assume the characteristic `U` is bounded by `C_U` and
the probe velocity by `C_ap` (the latter is the a priori bound, the former holds on the compact
support event).  Then at the left endpoint `α` the relative velocity is
`≤ (C_ap+C_U+Emax+4) Q` and the distance is `≤ (C_ap+C_U+Emax+5) p`. -/
private lemma grid_step_implication
    (B : VlasovBackground) {k : ℕ} (TG : TestGroup k) (i : Fin k)
    {s α β tstar Q p R C_ap C_U : ℝ} {Y U : ℝ → R3}
    (hts : TG.t₁ = s) (hsB : s ≤ B.T)
    (hαβ : α ≤ β) (hsub : Icc α β ⊆ Icc 0 s)
    (hlen : β - α ≤ min Q (p / Q))
    (hQpos : 0 < Q) (hQle1 : Q ≤ 1) (hp : 0 < p)
    (hRQ : R * (Real.log (TG.N : ℝ)) ^ 2 ≤ Q)
    (hg : ∀ t ∈ Icc 0 s, ‖TG.g i t‖ ≤ R * (Real.log (TG.N : ℝ)) ^ 2)
    (hvar : ∫ t in α..β, ‖TG.uDeriv i t‖ ≤ Q)
    (hU_cont : ContinuousOn U (Icc 0 s))
    (hY_int : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, Y b - Y a = ∫ t in a..b, U t)
    (hU_int : ∀ a ∈ Icc 0 s, ∀ b ∈ Icc 0 s, U b - U a = ∫ t in a..b, B.E t (Y t))
    (htstar : tstar ∈ Icc α β)
    (hshell : Q / 2 < probeB R (TG.v i) U tstar ∧ probeB R (TG.v i) U tstar ≤ Q)
    (hr : probeR (TG.x i) Y tstar ≤ p)
    (hVbound : ∀ t ∈ Icc 0 s, ‖TG.v i t‖ ≤ C_ap)
    (hUbound : ∀ t ∈ Icc 0 s, ‖U t‖ ≤ C_U)
    (hCap_nn : 0 ≤ C_ap) (hCU_nn : 0 ≤ C_U) :
    probeR (TG.x i) Y α ≤ (C_ap + C_U + B.Emax + 5) * p ∧
      ‖TG.v i α - U α‖ ≤ (C_ap + C_U + B.Emax + 4) * Q := by
  have h0α : 0 ≤ α := (hsub ⟨le_rfl, hαβ⟩).1
  have hβs : β ≤ s := (hsub ⟨hαβ, le_rfl⟩).2
  have h0s : 0 ≤ s := h0α.trans (hαβ.trans hβs)
  have hJ_eq : TG.J = Icc 0 s := by
    simp [GroupSystem.J, TG.ht₀, hts]
  have hsubJ : Icc α β ⊆ TG.J := by rwa [hJ_eq]
  have hαJ : α ∈ TG.J := hsubJ ⟨le_rfl, hαβ⟩
  have hβJ : β ∈ TG.J := hsubJ ⟨hαβ, le_rfl⟩
  have hstarJ : tstar ∈ TG.J := hsubJ htstar
  -- integrability of `‖u_i'‖` on `[α,β]`
  have hw_int0 : IntervalIntegrable (fun t => TG.uDeriv i t) volume 0 s := by
    simpa [TG.ht₀, hts] using TG.uDeriv_intervalIntegrable i
  have hw_int_αβ : IntervalIntegrable (fun t => ‖TG.uDeriv i t‖) volume α β := by
    refine (hw_int0.norm).mono_set ?_
    rw [uIcc_of_le hαβ, uIcc_of_le h0s]
    exact Icc_subset_Icc h0α hβs
  -- integral of `u_i'` over any subinterval of `[α,β]` is at most `Q` in norm
  have hInt_le : ∀ a b : ℝ, a ∈ Icc α β → b ∈ Icc α β →
      ‖∫ t in a..b, TG.uDeriv i t‖ ≤ Q := by
    intro a b ha hb
    have h1 : ‖∫ t in a..b, TG.uDeriv i t‖ ≤ |∫ t in a..b, ‖TG.uDeriv i t‖| :=
      intervalIntegral.norm_integral_le_abs_integral_norm
    refine h1.trans ?_
    rcases le_total a b with hab | hba
    · have hnn : 0 ≤ ∫ t in a..b, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_nonneg hab (fun t _ => norm_nonneg _)
      rw [abs_of_nonneg hnn]
      have hle : ∫ t in a..b, ‖TG.uDeriv i t‖ ≤
          ∫ t in α..β, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_mono_interval ha.1 hab hb.2
          (Filter.Eventually.of_forall fun t => norm_nonneg _) hw_int_αβ
      exact hle.trans hvar
    · have hnn : 0 ≤ ∫ t in b..a, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_nonneg hba (fun t _ => norm_nonneg _)
      have hle : ∫ t in b..a, ‖TG.uDeriv i t‖ ≤
          ∫ t in α..β, ‖TG.uDeriv i t‖ :=
        intervalIntegral.integral_mono_interval hb.1 hba ha.2
          (Filter.Eventually.of_forall fun t => norm_nonneg _) hw_int_αβ
      have habs : |∫ t in a..b, ‖TG.uDeriv i t‖| = ∫ t in b..a, ‖TG.uDeriv i t‖ := by
        rw [intervalIntegral.integral_symm b a, abs_neg, abs_of_nonneg hnn]
      rw [habs]
      exact hle.trans hvar
  have hnorm_u : ∀ t ∈ Icc α β, ‖TG.u i t - TG.u i tstar‖ ≤ Q := by
    intro t ht
    have heq : TG.u i t - TG.u i tstar = ∫ s in tstar..t, TG.uDeriv i s := by
      have h := TG.hu_int i tstar hstarJ t (hsubJ ht)
      simpa [GroupSystem.uDeriv, GroupSystem.partners] using h
    rw [heq]
    exact hInt_le tstar t htstar ht
  -- bound on the relative velocity at the hit time
  have hrel_star : ‖TG.v i tstar - U tstar‖ ≤ (C_ap + C_U + 1) * Q := by
    rcases lt_or_eq_of_le hQle1 with hlt | heq
    · have hmax_le : max (Real.sqrt R) ‖TG.v i tstar - U tstar‖ ≤ Q := by
        by_contra hgt
        push Not at hgt
        have hmin : Q < min 1 (max (Real.sqrt R) ‖TG.v i tstar - U tstar‖) :=
          lt_min hlt hgt
        have hb_le : probeB R (TG.v i) U tstar ≤ Q := hshell.2
        unfold probeB at hb_le
        linarith
      have hrel : ‖TG.v i tstar - U tstar‖ ≤ Q :=
        le_trans (le_max_right _ _) hmax_le
      have hK : (1 : ℝ) ≤ C_ap + C_U + 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hK hQpos.le
      linarith
    · have hrel : ‖TG.v i tstar - U tstar‖ ≤ C_ap + C_U := by
        calc ‖TG.v i tstar - U tstar‖ ≤ ‖TG.v i tstar‖ + ‖U tstar‖ := norm_sub_le _ _
          _ ≤ C_ap + C_U :=
            add_le_add (hVbound tstar (hsub htstar)) (hUbound tstar (hsub htstar))
      rw [heq]
      simp only [mul_one]
      linarith
  -- relative velocity stays `O(Q)` on the whole subinterval
  have hrel_t : ∀ t ∈ Icc α β,
      ‖TG.v i t - U t‖ ≤ (C_ap + C_U + B.Emax + 4) * Q := by
    intro t ht
    have htJ : t ∈ TG.J := hsubJ ht
    have ht_sub : t ∈ Icc 0 s := hsub ht
    have hstar_sub : tstar ∈ Icc 0 s := hsub htstar
    have hv_eq : TG.v i t - TG.v i tstar =
        (TG.u i t - TG.u i tstar) + (TG.g i t - TG.g i tstar) := by
      have h1 : TG.v i t = TG.u i t + TG.g i t := TG.hv_eq i t htJ
      have h2 : TG.v i tstar = TG.u i tstar + TG.g i tstar := TG.hv_eq i tstar hstarJ
      rw [h1, h2]
      abel
    have hv_bound : ‖TG.v i t - TG.v i tstar‖ ≤ 3 * Q := by
      calc ‖TG.v i t - TG.v i tstar‖
          = ‖(TG.u i t - TG.u i tstar) + (TG.g i t - TG.g i tstar)‖ := by rw [hv_eq]
        _ ≤ ‖TG.u i t - TG.u i tstar‖ + ‖TG.g i t - TG.g i tstar‖ := norm_add_le _ _
        _ ≤ Q + (‖TG.g i t‖ + ‖TG.g i tstar‖) := by
            gcongr
            · exact hnorm_u t ht
            · exact norm_sub_le _ _
        _ ≤ Q + (R * (Real.log (TG.N : ℝ)) ^ 2 + R * (Real.log (TG.N : ℝ)) ^ 2) := by
            gcongr
            · exact hg t ht_sub
            · exact hg tstar hstar_sub
        _ ≤ Q + (Q + Q) := by linarith [hRQ]
        _ = 3 * Q := by ring
    have hU_bound : ‖U t - U tstar‖ ≤ B.Emax * Q := by
      have heq : U t - U tstar = ∫ s in tstar..t, B.E s (Y s) :=
        hU_int tstar hstar_sub t ht_sub
      rw [heq]
      have hle : ‖∫ s in tstar..t, B.E s (Y s)‖ ≤ B.Emax * |t - tstar| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro u hu
        have hu_ab : u ∈ Icc α β := by
          have h1 : u ∈ uIcc tstar t := Set.uIoc_subset_uIcc hu
          have h2 : u ∈ Icc (min tstar t) (max tstar t) := by simpa [Set.uIcc] using h1
          exact ⟨(le_min htstar.1 ht.1).trans h2.1,
            h2.2.trans (max_le htstar.2 ht.2)⟩
        have hu_sub : u ∈ Icc 0 s := hsub hu_ab
        have hu_T : u ∈ Icc 0 B.T := ⟨hu_sub.1, hu_sub.2.trans hsB⟩
        exact B.hE_bound u hu_T (Y u)
      have habs : |t - tstar| ≤ Q := by
        have h1 : |t - tstar| ≤ β - α := by
          rw [abs_sub_le_iff]
          constructor <;> linarith [ht.1, ht.2, htstar.1, htstar.2]
        have h2 : β - α ≤ Q := hlen.trans (min_le_left _ _)
        exact h1.trans h2
      calc ‖∫ s in tstar..t, B.E s (Y s)‖ ≤ B.Emax * |t - tstar| := hle
        _ ≤ B.Emax * Q := mul_le_mul_of_nonneg_left habs B.hEmax
    have htri : ‖TG.v i t - U t‖ ≤ 3 * Q + (C_ap + C_U + 1) * Q + B.Emax * Q := by
      have h1 : TG.v i t - U t =
          (TG.v i t - TG.v i tstar) + (TG.v i tstar - U tstar) + (U tstar - U t) := by
        abel
      rw [h1]
      calc ‖(TG.v i t - TG.v i tstar) + (TG.v i tstar - U tstar) + (U tstar - U t)‖
          ≤ ‖(TG.v i t - TG.v i tstar) + (TG.v i tstar - U tstar)‖ + ‖U tstar - U t‖ :=
            norm_add_le _ _
        _ ≤ ‖TG.v i t - TG.v i tstar‖ + ‖TG.v i tstar - U tstar‖ + ‖U tstar - U t‖ := by
            gcongr
            exact norm_add_le _ _
        _ ≤ 3 * Q + (C_ap + C_U + 1) * Q + B.Emax * Q := by
            have h3 : ‖U tstar - U t‖ ≤ B.Emax * Q := by
              rw [norm_sub_rev]
              exact hU_bound
            linarith
    calc ‖TG.v i t - U t‖ ≤ 3 * Q + (C_ap + C_U + 1) * Q + B.Emax * Q := htri
      _ = (C_ap + C_U + B.Emax + 4) * Q := by ring
  -- the distance bound at the left endpoint
  have h0_star : 0 ≤ tstar - α := sub_nonneg.mpr htstar.1
  have hdiff_int : (TG.x i tstar - Y tstar) - (TG.x i α - Y α) =
      ∫ s in α..tstar, (TG.v i s - U s) := by
    have hx := TG.hx_int i α hαJ tstar hstarJ
    have hy := hY_int α (hsub ⟨le_rfl, hαβ⟩) tstar (hsub htstar)
    have hv_int : IntervalIntegrable (fun s => TG.v i s) volume α tstar := by
      refine ContinuousOn.intervalIntegrable_of_Icc htstar.1 ?_
      exact (TG.hv_cont i).mono (fun s hs => hsubJ ⟨hs.1, hs.2.trans htstar.2⟩)
    have hU_int' : IntervalIntegrable (fun s => U s) volume α tstar := by
      refine ContinuousOn.intervalIntegrable_of_Icc htstar.1 ?_
      exact hU_cont.mono (fun s hs => hsub ⟨hs.1, hs.2.trans htstar.2⟩)
    calc (TG.x i tstar - Y tstar) - (TG.x i α - Y α)
        = (TG.x i tstar - TG.x i α) - (Y tstar - Y α) := by abel
      _ = (∫ s in α..tstar, TG.v i s) - (∫ s in α..tstar, U s) := by rw [hx, hy]
      _ = ∫ s in α..tstar, (TG.v i s - U s) := by
          rw [intervalIntegral.integral_sub hv_int hU_int']
  have hA_le : ‖∫ s in α..tstar, (TG.v i s - U s)‖ ≤
      (C_ap + C_U + B.Emax + 4) * p := by
    have hbound : ‖∫ s in α..tstar, (TG.v i s - U s)‖ ≤
        (C_ap + C_U + B.Emax + 4) * Q * |tstar - α| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro u hu
      have hu_ab : u ∈ Icc α β := by
        have h1 : u ∈ uIcc α tstar := Set.uIoc_subset_uIcc hu
        have h2 : u ∈ Icc α tstar := by simpa [uIcc_of_le htstar.1] using h1
        exact ⟨h2.1, h2.2.trans htstar.2⟩
      exact hrel_t u hu_ab
    have habs : |tstar - α| ≤ β - α := by
      rw [abs_of_nonneg h0_star]
      linarith [htstar.2]
    have hcoef_nn : 0 ≤ C_ap + C_U + B.Emax + 4 := by linarith [B.hEmax]
    have h1 : (C_ap + C_U + B.Emax + 4) * Q * |tstar - α| ≤
        (C_ap + C_U + B.Emax + 4) * Q * (β - α) := by
      gcongr
    have h2 : (C_ap + C_U + B.Emax + 4) * Q * (β - α) ≤
        (C_ap + C_U + B.Emax + 4) * Q * (p / Q) := by
      have hle : β - α ≤ p / Q := hlen.trans (min_le_right _ _)
      gcongr
    have h3 : (C_ap + C_U + B.Emax + 4) * Q * (p / Q) =
        (C_ap + C_U + B.Emax + 4) * p := by
      field_simp
    linarith
  refine ⟨?_, hrel_t α ⟨le_rfl, hαβ⟩⟩
  have htri_r : ‖TG.x i α - Y α‖ ≤
      ‖TG.x i tstar - Y tstar‖ + ‖(TG.x i tstar - Y tstar) - (TG.x i α - Y α)‖ := by
    have heq : TG.x i α - Y α =
        (TG.x i tstar - Y tstar) - ((TG.x i tstar - Y tstar) - (TG.x i α - Y α)) := by
      abel
    have hnorm : ‖TG.x i α - Y α‖ =
        ‖(TG.x i tstar - Y tstar) - ((TG.x i tstar - Y tstar) - (TG.x i α - Y α))‖ :=
      congrArg norm heq
    calc ‖TG.x i α - Y α‖ =
          ‖(TG.x i tstar - Y tstar) - ((TG.x i tstar - Y tstar) - (TG.x i α - Y α))‖ := hnorm
      _ ≤ ‖TG.x i tstar - Y tstar‖ +
            ‖(TG.x i tstar - Y tstar) - (TG.x i α - Y α)‖ := norm_sub_le _ _
  calc probeR (TG.x i) Y α = ‖TG.x i α - Y α‖ := rfl
    _ ≤ ‖TG.x i tstar - Y tstar‖ +
          ‖(TG.x i tstar - Y tstar) - (TG.x i α - Y α)‖ := htri_r
    _ ≤ p + (C_ap + C_U + B.Emax + 4) * p := by
        gcongr
        · simpa [probeR] using hr
        · rw [hdiff_int]
          exact hA_le
    _ = (C_ap + C_U + B.Emax + 5) * p := by ring


/-! ### Bounded-density probability of a left-endpoint event -/

/-- For a fixed time `t`, the probability that `Y_j(t)` lies within `rpos` of `X(t)` and
`U_j(t)` lies within `rvel` of `X'(t)` is at most
`Cf * (4π/3)^2 * rpos^3 * rvel^3`. -/
private lemma probability_leftEndpoint_event
    (B : VlasovBackground) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : CharacteristicSample B N Ω) (j : Fin N) (X X' : ℝ → R3) {t rpos rvel : ℝ}
    (ht : t ∈ Icc (0 : ℝ) B.T) (hrpos : 0 ≤ rpos) (hrvel : 0 ≤ rvel) :
    S.P.real {ω : Ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
      ‖X' t - S.U j t ω‖ ≤ rvel} ≤
      B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by
  let Apos : Set R3 := Metric.closedBall (X t) rpos
  let Avel : Set R3 := Metric.closedBall (X' t) rvel
  let F : Set Ω := {ω | probeR X (fun u => S.Y j u ω) t ≤ rpos ∧
        ‖X' t - S.U j t ω‖ ≤ rvel}
  have hF_eq : F = (fun ω : Ω => (S.Y j t ω, S.U j t ω)) ⁻¹' (Apos ×ˢ Avel) := by
    ext ω
    simp [F, Apos, Avel, probeR, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
  have hpair_meas : Measurable (fun ω : Ω => (S.Y j t ω, S.U j t ω)) :=
    (S.measurable_Y j t).prodMk (S.measurable_U j t)
  have hA_meas : MeasurableSet (Apos ×ˢ Avel) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hP_F : S.P F = phaseDensity (B.f t) (Apos ×ˢ Avel) := by
    rw [hF_eq, ← Measure.map_apply hpair_meas hA_meas, S.law_at_time j ht]
  have hdens := CharacteristicSample.phaseDensity_apply_le B ht hA_meas
  have hvol_ne_top : volume (Apos ×ˢ Avel) ≠ ⊤ := by
    change volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel) ≠ ⊤
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  have hreal_dens : (phaseDensity (B.f t)).real (Apos ×ˢ Avel) ≤
      (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := by
    rw [measureReal_def]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne_top) hdens
  have hvol_real : (volume (Apos ×ˢ Avel)).toReal =
      (rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3)) := by
    change (volume (Metric.closedBall (X t) rpos ×ˢ
      Metric.closedBall (X' t) rvel)).toReal = _
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hrpos, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hrvel]
  calc S.P.real F = (phaseDensity (B.f t)).real (Apos ×ˢ Avel) := by
        rw [measureReal_def, measureReal_def, hP_F]
    _ ≤ (ENNReal.ofReal B.Cf * volume (Apos ×ˢ Avel)).toReal := hreal_dens
    _ = B.Cf * (volume (Apos ×ˢ Avel)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal B.hCf.le]
    _ = B.Cf * ((rpos ^ 3 * (Real.pi * 4 / 3)) * (rvel ^ 3 * (Real.pi * 4 / 3))) := by
        rw [hvol_real]
    _ = B.Cf * ((4 * Real.pi / 3) ^ 2) * rpos ^ 3 * rvel ^ 3 := by ring


/-! ### The hitting-probability estimate `(eq:grid)` -/

set_option maxHeartbeats 1600000 in
/-- **Hitting-probability estimate `(eq:grid)`.**  For a probe member `(TG,i)` at scale `R`,
a characteristic `j`, a closed interval `[a,b] ⊆ [0,s]` of length at most `2h`, and a scale
`Q ∈ (0,1]` with `R (log N)^2 ≤ Q`, we have
\[
  \mathbb{P}\{\exists t\in[a,b]: Q/2 < b(t) \leq Q,\ r(t) \leq p\}
    \leq C(1+Q^{-1}+hQ/p)Q^3p^3,
\]
where `C > 0` depends only on the background `B` and `k_star`. -/
theorem probeGrid_hitting_probability (B : VlasovBackground) (k_star : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 256 ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (S : CharacteristicSample B N Ω)
        (R s : ℝ), 0 < R → R ≤ 1 → 0 ≤ s → s ≤ B.T →
        (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R →
        ∀ {k : ℕ} (TG : TestGroup k) (i : Fin k),
          IsProbeMember B N k_star R s TG i →
          ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ s →
          b - a ≤ 2 * probeH N →
          ∀ {Q p : ℝ}, 0 < Q → Q ≤ 1 →
          R * (Real.log (N : ℝ)) ^ 2 ≤ Q → 0 < p →
          S.P.real {ω : Ω | ∃ t ∈ Icc a b,
              Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
              probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q ∧
              probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p}
            ≤ C * (1 + Q⁻¹ + probeH N * Q / p) * Q ^ 3 * p ^ 3 := by
  obtain ⟨C_ap, hCap_pos, hGM⟩ :=
    TestGroup.lemma_1_2 k_star B.L0 1 B.C0 B.Emax B.hL0 (by norm_num) (by linarith [B.hC0]) B.hEmax
  let C_U : ℝ := B.C0 + B.Emax
  let C_rel : ℝ := C_ap + C_U + B.Emax + 4
  let C_r : ℝ := C_ap + C_U + B.Emax + 5
  let Kden : ℝ := B.Cf * ((4 * Real.pi / 3) ^ 2) * C_r ^ 3 * C_rel ^ 3
  let C : ℝ := (C_ap + 3) * Kden
  have hCU_pos : 0 < C_U := by
    dsimp [C_U]
    linarith [B.hC0, B.hEmax]
  have hCrel_pos : 0 < C_rel := by
    dsimp [C_rel]
    linarith [hCap_pos, hCU_pos, B.hEmax]
  have hCr_pos : 0 < C_r := by
    dsimp [C_r]
    linarith [hCap_pos, hCU_pos, B.hEmax]
  have hKden_pos : 0 < Kden := by
    dsimp [Kden]
    have hpi : (0 : ℝ) < (4 * Real.pi / 3) ^ 2 := by positivity
    exact mul_pos (mul_pos (mul_pos B.hCf hpi) (pow_pos hCr_pos 3)) (pow_pos hCrel_pos 3)
  have hC_pos : 0 < C := by
    dsimp [C]
    exact mul_pos (by linarith) hKden_pos
  refine ⟨C, hC_pos, ?_⟩
  intro N hN Ω _ S R s hR0 hR1 h0s hsB hRlower k TG i hIs j a b h0a hab hbs hlen2 Q p
    hQpos hQle1 hRQ hp
  rcases hIs with ⟨hk, hNet⟩
  simp only [IsNetGroup] at hNet
  rcases hNet with ⟨hTN, hTt, hTL0, hTC0, hTEmax, hTG1, hTcls, hFfield, hgpert⟩
  have hJ_eq : TG.J = Icc 0 s := by
    simp [GroupSystem.J, TG.ht₀, hTt]
  have hCap_nn : 0 ≤ C_ap := hCap_pos.le
  have hCU_nn : 0 ≤ C_U := hCU_pos.le
  -- a priori bounds
  obtain ⟨hxvJ, huIntJ, _, _⟩ := hGM k hk TG hTL0 hTG1 hTC0 hTEmax
  have hVbound : ∀ t ∈ Icc 0 s, ‖TG.v i t‖ ≤ C_ap := by
    intro t ht
    have htJ : t ∈ TG.J := by rwa [hJ_eq]
    have h := hxvJ i t htJ
    have hx_nn : 0 ≤ ‖TG.x i t‖ := norm_nonneg _
    linarith
  have hvarTotal : ∫ t in (0 : ℝ)..s, ‖TG.uDeriv i t‖ ≤ C_ap := by
    have h := huIntJ i
    simpa [TG.ht₀, hTt] using h
  have hg : ∀ t ∈ Icc 0 s, ‖TG.g i t‖ ≤ R * (Real.log (TG.N : ℝ)) ^ 2 := by
    intro t ht
    have htJ : t ∈ TG.J := by rwa [hJ_eq]
    have h := hgpert i t htJ
    have hN_eq : (N : ℝ) = TG.N := hTN.symm
    simpa [hN_eq] using h
  have hRQ' : R * (Real.log (TG.N : ℝ)) ^ 2 ≤ Q := by
    have hN_eq : (N : ℝ) = TG.N := hTN.symm
    simpa [hN_eq] using hRQ
  -- `h = (log N)^{-4/5} ≤ 1`
  let h : ℝ := probeH N
  have hh_pos : 0 < h := probeH_pos (by omega : 1 < N)
  have hh_nn : 0 ≤ h := hh_pos.le
  have hlog_ge_one : 1 ≤ Real.log (N : ℝ) := by
    have hN256 : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      have hpow : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [hpow, Real.log_pow]
      norm_num
    have h1 : Real.log (256 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) hN256
    have h2 : 1 ≤ Real.log (256 : ℝ) := by
      rw [hlog256]
      have := Real.log_two_gt_d9
      nlinarith
    exact h2.trans h1
  have hh_le_one : h ≤ 1 := by
    dsimp [h, probeH]
    exact Real.rpow_le_one_of_one_le_of_nonpos hlog_ge_one (by norm_num)
  -- the support event
  let A : Set Ω := {ω | ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0}
  have hA_zero : S.P Aᶜ = 0 := by
    have hAeq : Aᶜ = {ω : Ω | ¬ (‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0)} := by
      ext ω
      simp [A]
    rw [hAeq]
    exact measure_support_compl_zero (B := B) S j
  have hA_real_zero : S.P.real Aᶜ = 0 := by
    rw [measureReal_def, hA_zero]
    simp
  -- the partition
  let L : ℝ := min Q (p / Q)
  have hLpos : 0 < L := lt_min hQpos (div_pos hp hQpos)
  let w : ℝ → ℝ := fun t => ‖TG.uDeriv i t‖
  have hw_int0 : IntervalIntegrable (fun t => TG.uDeriv i t) volume (0 : ℝ) s := by
    simpa [TG.ht₀, hTt] using TG.uDeriv_intervalIntegrable i
  have hw_int_ab : IntervalIntegrable w volume a b := by
    refine (hw_int0.norm).mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le h0s]
    exact Icc_subset_Icc h0a hbs
  have hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t := fun t _ => norm_nonneg _
  have hwM : ∫ t in a..b, w t ≤ C_ap := by
    have h1 : ∫ t in a..b, w t ≤ ∫ t in (0 : ℝ)..s, w t := by
      refine intervalIntegral.integral_mono_interval h0a hab hbs ?_ ?_
      · exact Filter.Eventually.of_forall fun t => norm_nonneg _
      · exact hw_int0.norm
    exact h1.trans hvarTotal
  obtain ⟨m, sPart, hm_pos, hs0, hslast, hsmono, hslength, hsint, hcount⟩ :=
    exists_grid_partition hab hLpos hQpos hCap_nn hw_int_ab hw_nonneg hwM
  have hs_mono : Monotone sPart := (Fin.monotone_iff_le_succ).mpr hsmono
  -- count bound
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hcount2 : (m : ℝ) ≤ (C_ap + 3) * (1 + Q⁻¹ + h * Q / p) := by
    have hba_div : (b - a) / L ≤ (b - a) / Q + (b - a) * Q / p := by
      dsimp [L]
      rcases le_total Q (p / Q) with hQP | hPQ
      · rw [min_eq_left hQP]
        have h1 : 0 ≤ (b - a) * Q / p :=
          div_nonneg (mul_nonneg hba_nn hQpos.le) hp.le
        linarith
      · rw [min_eq_right hPQ]
        have h1 : (b - a) / (p / Q) = (b - a) * Q / p := by
          field_simp
        rw [h1]
        have h2 : 0 ≤ (b - a) / Q := div_nonneg hba_nn hQpos.le
        linarith
    have hba_div2 : (b - a) / L ≤ 2 / Q + 2 * (h * Q / p) := by
      calc (b - a) / L ≤ (b - a) / Q + (b - a) * Q / p := hba_div
        _ ≤ 2 * h / Q + 2 * h * Q / p := by
            have h1 : (b - a) / Q ≤ 2 * h / Q := by gcongr
            have h2 : (b - a) * Q / p ≤ 2 * h * Q / p := by gcongr
            linarith
        _ ≤ 2 / Q + 2 * (h * Q / p) := by
            have hdiv : 2 * h / Q ≤ 2 / Q := by
              apply div_le_div_of_nonneg_right _ hQpos.le
              linarith
            have heq : 2 * h * Q / p = 2 * (h * Q / p) := by ring
            rw [heq]
            linarith
    have hsum : C_ap / Q + 2 / Q = (C_ap + 2) / Q := by
      rw [← add_div]
    have hcount3 : (m : ℝ) ≤ 2 + (C_ap + 2) / Q + 2 * (h * Q / p) := by
      have h1 := hcount
      have h2 := hba_div2
      linarith
    have hterm1 : (C_ap + 2) / Q ≤ (C_ap + 3) * Q⁻¹ := by
      have hle : C_ap + 2 ≤ C_ap + 3 := by linarith
      have hdiv : (C_ap + 2) / Q ≤ (C_ap + 3) / Q :=
        div_le_div_of_nonneg_right hle hQpos.le
      have heq : (C_ap + 3) / Q = (C_ap + 3) * Q⁻¹ := by field_simp
      linarith
    have hterm2 : 2 * (h * Q / p) ≤ (C_ap + 3) * (h * Q / p) := by
      have hle : (2 : ℝ) ≤ C_ap + 3 := by linarith
      have hnn : 0 ≤ h * Q / p := div_nonneg (mul_nonneg hh_nn hQpos.le) hp.le
      nlinarith
    have hconst : (2 : ℝ) ≤ C_ap + 3 := by linarith
    have hexp : (C_ap + 3) * (1 + Q⁻¹ + h * Q / p) =
        (C_ap + 3) + (C_ap + 3) * Q⁻¹ + (C_ap + 3) * (h * Q / p) := by ring
    linarith
  -- left-endpoint events
  let F : Fin m → Set Ω := fun r =>
    {ω | probeR (TG.x i) (fun u => S.Y j u ω) (sPart r.castSucc) ≤ C_r * p ∧
      ‖TG.v i (sPart r.castSucc) - S.U j (sPart r.castSucc) ω‖ ≤ C_rel * Q}
  let E : Set Ω := {ω | ∃ t ∈ Icc a b,
      Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
      probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q ∧
      probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p}
  have hs_mem : ∀ idx : Fin (m + 1), sPart idx ∈ Icc a b := by
    intro idx
    constructor
    · have h := hs_mono (Fin.zero_le idx)
      simpa [hs0] using h
    · have h := hs_mono (Fin.le_last idx)
      simpa [hslast] using h
  -- the deterministic covering of `E ∩ A` by the left-endpoint events
  have hE_sub : E ∩ A ⊆ ⋃ r : Fin m, F r := by
    intro ω hω
    have hE : ∃ t ∈ Icc a b,
        Q / 2 < probeB R (TG.v i) (fun u => S.U j u ω) t ∧
        probeB R (TG.v i) (fun u => S.U j u ω) t ≤ Q ∧
        probeR (TG.x i) (fun u => S.Y j u ω) t ≤ p := by
      simpa [E] using hω.1
    have hA : ‖(S.Z j ω).1‖ + ‖(S.Z j ω).2‖ ≤ B.C0 := by
      simpa [A] using hω.2
    rcases hE with ⟨tstar, htstar_ab, hQ2lt, hQle, hr⟩
    obtain ⟨r, hr_mem⟩ := exists_piece_of_partition hm_pos hs0 hslast htstar_ab
    have hα_mem : sPart r.castSucc ∈ Icc a b := hs_mem r.castSucc
    have hβ_mem : sPart r.succ ∈ Icc a b := hs_mem r.succ
    have hαβ : sPart r.castSucc ≤ sPart r.succ := hsmono r
    have hsub : Icc (sPart r.castSucc) (sPart r.succ) ⊆ Icc 0 s := by
      intro u hu
      exact ⟨h0a.trans (hα_mem.1.trans hu.1),
        hu.2.trans (hβ_mem.2.trans hbs)⟩
    let Yfun : ℝ → R3 := fun t => S.Y j t ω
    let Ufun : ℝ → R3 := fun t => S.U j t ω
    have hU_cont : ContinuousOn Ufun (Icc 0 s) :=
      (S.continuousOn_U j ω).mono (Icc_subset_Icc le_rfl hsB)
    have hY_int : ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 s, Yfun y - Yfun x = ∫ t in x..y, Ufun t := by
      intro x hx y hy
      exact characteristic_Y_sub S j ω ⟨hx.1, hx.2.trans hsB⟩ ⟨hy.1, hy.2.trans hsB⟩
    have hU_int : ∀ x ∈ Icc 0 s, ∀ y ∈ Icc 0 s, Ufun y - Ufun x =
        ∫ t in x..y, B.E t (Yfun t) := by
      intro x hx y hy
      exact characteristic_U_sub S j ω ⟨hx.1, hx.2.trans hsB⟩ ⟨hy.1, hy.2.trans hsB⟩
    have hUbound : ∀ t ∈ Icc 0 s, ‖Ufun t‖ ≤ C_U := by
      intro t ht
      have htT : t ∈ Icc (0 : ℝ) B.T := ⟨ht.1, ht.2.trans hsB⟩
      have hZ2_le : ‖(S.Z j ω).2‖ ≤ B.C0 := by
        have h1 : 0 ≤ ‖(S.Z j ω).1‖ := norm_nonneg _
        linarith
      have hU_eq : Ufun t = (S.Z j ω).2 + ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω) := by
        have hsubu := S.U_sub j ω htT
        calc Ufun t = (S.Z j ω).2 + (Ufun t - (S.Z j ω).2) := by abel
          _ = (S.Z j ω).2 + ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω) := by rw [hsubu]
      have hint_le : ‖∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ ≤ B.Emax * t := by
        have hle : ‖∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ ≤ B.Emax * |t - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
          intro u hu
          have hu1 : u ∈ uIcc (0 : ℝ) t := Set.uIoc_subset_uIcc hu
          have hu2 : u ∈ Icc (0 : ℝ) t := by simpa [uIcc_of_le ht.1] using hu1
          have huT : u ∈ Icc (0 : ℝ) B.T := ⟨hu2.1, hu2.2.trans (ht.2.trans hsB)⟩
          exact B.hE_bound u huT (S.Y j u ω)
        rw [sub_zero, abs_of_nonneg ht.1] at hle
        exact hle
      calc ‖Ufun t‖ = ‖(S.Z j ω).2 + ∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ := by
            rw [hU_eq]
        _ ≤ ‖(S.Z j ω).2‖ + ‖∫ s in (0 : ℝ)..t, B.E s (S.Y j s ω)‖ := norm_add_le _ _
        _ ≤ B.C0 + B.Emax * t := add_le_add hZ2_le hint_le
        _ ≤ C_U := by
            dsimp [C_U]
            have ht1 : t ≤ 1 := htT.2.trans B.hT_le_one
            nlinarith [B.hEmax, ht1]
    have hstep := grid_step_implication B (k := k) TG i
      (s := s) (α := sPart r.castSucc) (β := sPart r.succ) (tstar := tstar)
      (Q := Q) (p := p) (R := R) (C_ap := C_ap) (C_U := C_U)
      (Y := Yfun) (U := Ufun)
      hTt hsB hαβ hsub (by simpa [L] using hslength r)
      hQpos hQle1 hp hRQ' hg (by simpa [w] using hsint r) hU_cont hY_int hU_int
      hr_mem ⟨hQ2lt, hQle⟩ hr hVbound hUbound hCap_nn hCU_nn
    refine mem_iUnion.mpr ⟨r, ?_⟩
    change probeR (TG.x i) Yfun (sPart r.castSucc) ≤ C_r * p ∧
      ‖TG.v i (sPart r.castSucc) - Ufun (sPart r.castSucc)‖ ≤ C_rel * Q
    exact ⟨by simpa [C_r] using hstep.1, by simpa [C_rel] using hstep.2⟩
  -- finite union bound
  have hfin_union : S.P (⋃ r : Fin m, F r) ≠ ⊤ := by
    have h1 : S.P (⋃ r : Fin m, F r) ≤ S.P Set.univ := measure_mono (subset_univ _)
    have h2 : S.P Set.univ = 1 := S.hP.measure_univ
    rw [h2] at h1
    exact ne_top_of_le_ne_top (by norm_num) h1
  have hE_le : S.P.real E ≤ S.P.real (E ∩ A) := by
    have hsubE : E ⊆ (E ∩ A) ∪ Aᶜ := by
      intro ω hω
      by_cases hm : ω ∈ A
      · exact Or.inl ⟨hω, hm⟩
      · exact Or.inr hm
    have hfin : S.P ((E ∩ A) ∪ Aᶜ) ≠ ⊤ := by
      have h1 : S.P ((E ∩ A) ∪ Aᶜ) ≤ S.P Set.univ := measure_mono (subset_univ _)
      have h2 : S.P Set.univ = 1 := S.hP.measure_univ
      rw [h2] at h1
      exact ne_top_of_le_ne_top (by norm_num) h1
    have h1 : S.P.real E ≤ S.P.real ((E ∩ A) ∪ Aᶜ) := measureReal_mono hsubE hfin
    have h2 : S.P.real ((E ∩ A) ∪ Aᶜ) ≤ S.P.real (E ∩ A) + S.P.real Aᶜ :=
      measureReal_union_le _ _
    rw [hA_real_zero] at h2
    linarith
  have hunion : S.P.real (E ∩ A) ≤ S.P.real (⋃ r : Fin m, F r) :=
    measureReal_mono hE_sub hfin_union
  have hsum : S.P.real (⋃ r : Fin m, F r) ≤ ∑ r : Fin m, S.P.real (F r) :=
    measureReal_iUnion_fintype_le F
  -- probability of each left-endpoint event
  have hFr : ∀ r : Fin m, S.P.real (F r) ≤ Kden * p ^ 3 * Q ^ 3 := by
    intro r
    have hαT : sPart r.castSucc ∈ Icc (0 : ℝ) B.T :=
      ⟨h0a.trans (hs_mem r.castSucc).1,
        ((hs_mem r.castSucc).2.trans hbs).trans hsB⟩
    have hprob := probability_leftEndpoint_event (B := B) (N := N) (Ω := Ω) (S := S)
      (j := j) (X := TG.x i) (X' := TG.v i) (t := sPart r.castSucc)
      (rpos := C_r * p) (rvel := C_rel * Q) hαT
      (mul_nonneg hCr_pos.le hp.le) (mul_nonneg hCrel_pos.le hQpos.le)
    have hset : {ω : Ω | probeR (TG.x i) (fun u => S.Y j u ω) (sPart r.castSucc) ≤
          C_r * p ∧ ‖TG.v i (sPart r.castSucc) - S.U j (sPart r.castSucc) ω‖ ≤
          C_rel * Q} = F r := rfl
    rw [hset] at hprob
    calc S.P.real (F r) ≤
          B.Cf * ((4 * Real.pi / 3) ^ 2) * (C_r * p) ^ 3 * (C_rel * Q) ^ 3 := hprob
      _ = Kden * p ^ 3 * Q ^ 3 := by
          dsimp [Kden]
          ring
  have hsum_le : ∑ r : Fin m, S.P.real (F r) ≤
      ∑ _r : Fin m, Kden * p ^ 3 * Q ^ 3 :=
    Finset.sum_le_sum fun r _ => hFr r
  have hsum_const : ∑ _r : Fin m, Kden * p ^ 3 * Q ^ 3 =
      (m : ℝ) * (Kden * p ^ 3 * Q ^ 3) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmain : S.P.real E ≤ (m : ℝ) * (Kden * p ^ 3 * Q ^ 3) := by
    calc S.P.real E ≤ S.P.real (E ∩ A) := hE_le
      _ ≤ S.P.real (⋃ r : Fin m, F r) := hunion
      _ ≤ ∑ r : Fin m, S.P.real (F r) := hsum
      _ ≤ ∑ _r : Fin m, Kden * p ^ 3 * Q ^ 3 := hsum_le
      _ = (m : ℝ) * (Kden * p ^ 3 * Q ^ 3) := hsum_const
  have hmain2 : S.P.real E ≤
      ((C_ap + 3) * (1 + Q⁻¹ + h * Q / p)) * (Kden * p ^ 3 * Q ^ 3) := by
    refine hmain.trans ?_
    have hnonneg : 0 ≤ Kden * p ^ 3 * Q ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right hcount2 hnonneg
  calc S.P.real E ≤ ((C_ap + 3) * (1 + Q⁻¹ + h * Q / p)) *
        (Kden * p ^ 3 * Q ^ 3) := hmain2
    _ = C * (1 + Q⁻¹ + probeH N * Q / p) * Q ^ 3 * p ^ 3 := by
        dsimp [C, h]
        ring

end Section1
end CoulombR3
