import CoulombR3.Section1.Probe
import CoulombR3.Section1.Characteristic

/-!
# A probe group together with one characteristic

For a probe member `X = TG.x i`, the proof of `(eq:single)` in Proposition `p:test` applies the
occupation-time estimate to the probe test group with the characteristic `(Y_j,U_j)` adjoined
as a singleton class.  This file constructs that combined `GroupSystem`.
-/

open scoped BigOperators
open MeasureTheory Set

namespace CoulombR3
namespace Section1

namespace VlasovBackground

/-- Clamp time to `[0,T]` to obtain a globally spatial-Lipschitz field.  On the physical time
interval it agrees with `E`. -/
noncomputable def clampE (B : VlasovBackground) (t : ℝ) (x : R3) : R3 :=
  B.E (max 0 (min t B.T)) x

lemma clamp_mem_Icc (B : VlasovBackground) (t : ℝ) :
    max 0 (min t B.T) ∈ Icc (0 : ℝ) B.T := by
  refine ⟨le_max_left _ _, ?_⟩
  exact max_le B.hT.le (min_le_right _ _)

lemma clampE_eq (B : VlasovBackground) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) B.T) :
    B.clampE t = B.E t := by
  funext x
  have hmin : min t B.T = t := min_eq_left ht.2
  have hmax : max 0 t = t := max_eq_right ht.1
  simp [clampE, hmin, hmax]

lemma clampE_lip (B : VlasovBackground) (t : ℝ) (x y : R3) :
    ‖B.clampE t x - B.clampE t y‖ ≤ B.L0 * ‖x - y‖ :=
  B.hE_lip _ (B.clamp_mem_Icc t) x y

end VlasovBackground

namespace CharacteristicSample

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- If the probe's time interval ends no later than `T`, it is contained in the background
time interval. -/
lemma mem_background_Icc {k : ℕ} {TG : TestGroup k} (hT : TG.t₁ ≤ B.T) {t : ℝ} (ht : t ∈ TG.J) :
    t ∈ Icc (0 : ℝ) B.T := by
  have ht' : t ∈ Icc (0 : ℝ) TG.t₁ := by
    simpa [GroupSystem.J, TG.ht₀] using ht
  exact ⟨ht'.1, ht'.2.trans hT⟩

lemma subset_J_of_t₁_le {k : ℕ} {TG : TestGroup k} (hT : TG.t₁ ≤ B.T) : TG.J ⊆ Icc (0 : ℝ) B.T :=
  fun _ ht => mem_background_Icc hT ht

end CharacteristicSample

namespace TestGroup

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The combined group consisting of a probe test group and one independent characteristic as
a singleton class.  The characteristic is defined by the background flow applied to the sample
point `S.Z j ω`. -/
noncomputable def probeWithCharacteristic (S : CharacteristicSample B N Ω) (ω : Ω) (j : Fin N)
    {k : ℕ} (TG : TestGroup k) (hT : TG.t₁ ≤ B.T)
    (hfield : ∀ i, ∀ t ∈ TG.J, TG.F i t = B.E t (TG.x i t))
    (hL0 : TG.L₀ = B.L0) :
    GroupSystem (k + 1) := by
  classical
  let Z : PhasePoint := S.Z j ω
  let Y : ℝ → R3 := fun t => (B.Φ t Z).1
  let U : ℝ → R3 := fun t => (B.Φ t Z).2
  have hY_cont : ContinuousOn Y TG.J :=
    (S.continuousOn_Y j ω).mono (CharacteristicSample.subset_J_of_t₁_le (B := B) hT)
  have hU_cont : ContinuousOn U TG.J :=
    (S.continuousOn_U j ω).mono (CharacteristicSample.subset_J_of_t₁_le (B := B) hT)
  have hY_cont' : ContinuousOn Y (Icc (0 : ℝ) TG.t₁) := by
    simpa [GroupSystem.J, TG.ht₀] using hY_cont
  have hU_cont' : ContinuousOn U (Icc (0 : ℝ) TG.t₁) := by
    simpa [GroupSystem.J, TG.ht₀] using hU_cont
  have hU_int_of (b : ℝ) (hb : b ∈ TG.J) :
      IntervalIntegrable (fun t => U t) volume (0 : ℝ) b := by
    have hbJ : b ∈ Icc (0 : ℝ) TG.t₁ := by
      simpa [GroupSystem.J, TG.ht₀] using hb
    exact ContinuousOn.intervalIntegrable_of_Icc hbJ.1
      (hU_cont'.mono (Icc_subset_Icc le_rfl hbJ.2))
  have hY_int : ∀ a ∈ TG.J, ∀ b ∈ TG.J, Y b - Y a = ∫ t in a..b, U t := by
    intro a ha b hb
    have haT := CharacteristicSample.mem_background_Icc (B := B) hT ha
    have hbT := CharacteristicSample.mem_background_Icc (B := B) hT hb
    have hYa : Y a - Z.1 = ∫ t in (0 : ℝ)..a, U t := by
      simpa [Y, U, Z] using B.hΦ_ode_pos a haT Z
    have hYb : Y b - Z.1 = ∫ t in (0 : ℝ)..b, U t := by
      simpa [Y, U, Z] using B.hΦ_ode_pos b hbT Z
    have hint_b : IntervalIntegrable (fun t => U t) volume (0 : ℝ) b := hU_int_of b hb
    have hint_a : IntervalIntegrable (fun t => U t) volume (0 : ℝ) a := hU_int_of a ha
    calc
      Y b - Y a = (Y b - Z.1) - (Y a - Z.1) := by abel
      _ = (∫ t in (0 : ℝ)..b, U t) - (∫ t in (0 : ℝ)..a, U t) := by rw [hYb, hYa]
      _ = ∫ t in a..b, U t := intervalIntegral.integral_interval_sub_left hint_b hint_a
  have hE_comp : ContinuousOn (fun t => B.E t (Y t)) TG.J := by
    have hmap : ContinuousOn (fun t => (t, Y t)) TG.J := continuousOn_id.prodMk hY_cont
    have hmaps : MapsTo (fun t => (t, Y t)) TG.J (Icc (0 : ℝ) B.T ×ˢ (Set.univ : Set R3)) := by
      intro t ht
      exact ⟨CharacteristicSample.mem_background_Icc (B := B) hT ht, Set.mem_univ _⟩
    simpa [Function.comp_def, Function.uncurry] using B.hE_cont.comp' hmap hmaps
  have hE_comp' : ContinuousOn (fun t => B.E t (Y t)) (Icc (0 : ℝ) TG.t₁) := by
    simpa [GroupSystem.J, TG.ht₀] using hE_comp
  have hFY_cont : ContinuousOn (fun t => B.clampE t (Y t)) TG.J :=
    hE_comp.congr (fun t ht => by
      have hmem := CharacteristicSample.mem_background_Icc (B := B) hT ht
      exact congrFun (B.clampE_eq hmem) (Y t))
  have hU_int : ∀ a ∈ TG.J, ∀ b ∈ TG.J, U b - U a = ∫ t in a..b, B.clampE t (Y t) := by
    intro a ha b hb
    have haT := CharacteristicSample.mem_background_Icc (B := B) hT ha
    have hbT := CharacteristicSample.mem_background_Icc (B := B) hT hb
    have hUa : U a - Z.2 = ∫ t in (0 : ℝ)..a, B.E t (Y t) := by
      simpa [Y, U, Z] using B.hΦ_ode_vel a haT Z
    have hUb : U b - Z.2 = ∫ t in (0 : ℝ)..b, B.E t (Y t) := by
      simpa [Y, U, Z] using B.hΦ_ode_vel b hbT Z
    have haJ : a ∈ Icc (0 : ℝ) TG.t₁ := by simpa [GroupSystem.J, TG.ht₀] using ha
    have hbJ : b ∈ Icc (0 : ℝ) TG.t₁ := by simpa [GroupSystem.J, TG.ht₀] using hb
    have hint_b : IntervalIntegrable (fun t => B.E t (Y t)) volume (0 : ℝ) b := by
      have hcont : ContinuousOn (fun t => B.E t (Y t)) (Icc (0 : ℝ) b) :=
        hE_comp'.mono (Icc_subset_Icc le_rfl hbJ.2)
      exact ContinuousOn.intervalIntegrable_of_Icc hbJ.1 hcont
    have hint_a : IntervalIntegrable (fun t => B.E t (Y t)) volume (0 : ℝ) a := by
      have hcont : ContinuousOn (fun t => B.E t (Y t)) (Icc (0 : ℝ) a) :=
        hE_comp'.mono (Icc_subset_Icc le_rfl haJ.2)
      exact ContinuousOn.intervalIntegrable_of_Icc haJ.1 hcont
    calc
      U b - U a = (U b - Z.2) - (U a - Z.2) := by abel
      _ = (∫ t in (0 : ℝ)..b, B.E t (Y t)) - (∫ t in (0 : ℝ)..a, B.E t (Y t)) := by
        rw [hUb, hUa]
      _ = ∫ t in a..b, B.E t (Y t) :=
        intervalIntegral.integral_interval_sub_left hint_b hint_a
      _ = ∫ t in a..b, B.clampE t (Y t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        have htJ : t ∈ TG.J := by
          have hmin : (0 : ℝ) ≤ min a b := le_min haJ.1 hbJ.1
          have hmax : max a b ≤ TG.t₁ := max_le haJ.2 hbJ.2
          have htI : t ∈ Icc (0 : ℝ) TG.t₁ := ⟨hmin.trans ht.1, ht.2.trans hmax⟩
          simpa [GroupSystem.J, TG.ht₀] using htI
        have hmem := CharacteristicSample.mem_background_Icc (B := B) hT htJ
        exact (congrFun (B.clampE_eq hmem) (Y t)).symm
  refine TG.appendCharacteristic B.clampE ?_ ?_ Y U hY_cont hU_cont hY_int hU_int hFY_cont
  · intro i t ht
    rw [hfield i t ht]
    have hmem := CharacteristicSample.mem_background_Icc (B := B) hT ht
    exact (congrFun (B.clampE_eq hmem) (TG.x i t)).symm
  · intro t x y
    rw [hL0]
    exact B.clampE_lip t x y

section ProbeWithCharacteristicLemmas

variable {B : VlasovBackground} {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable (S : CharacteristicSample B N Ω) (ω : Ω) (j : Fin N)
variable {k : ℕ} (TG : TestGroup k) (hT : TG.t₁ ≤ B.T)
variable (hfield : ∀ i, ∀ t ∈ TG.J, TG.F i t = B.E t (TG.x i t))
variable (hL0 : TG.L₀ = B.L0)

@[simp] lemma probeWithCharacteristic_t₀ :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).t₀ = TG.t₀ := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_t₁ :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).t₁ = TG.t₁ := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_N :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).N = TG.N := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_L₀ :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).L₀ = TG.L₀ := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_x_castSucc (i : Fin k) :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).x i.castSucc = TG.x i := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_v_castSucc (i : Fin k) :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).v i.castSucc = TG.v i := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_u_castSucc (i : Fin k) :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).u i.castSucc = TG.u i := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_g_castSucc (i : Fin k) :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).g i.castSucc = TG.g i := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_F_castSucc (i : Fin k) :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).F i.castSucc = TG.F i := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_B_castSucc (i : Fin k) :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).B i.castSucc = TG.B i := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_x_last :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).x (Fin.last k) =
      fun t => (B.Φ t (S.Z j ω)).1 := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_v_last :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).v (Fin.last k) =
      fun t => (B.Φ t (S.Z j ω)).2 := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_u_last :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).u (Fin.last k) =
      fun t => (B.Φ t (S.Z j ω)).2 := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_g_last :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).g (Fin.last k) = fun _ => 0 := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_F_last :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).F (Fin.last k) =
      fun t => B.clampE t ((B.Φ t (S.Z j ω)).1) := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_B_last :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).B (Fin.last k) = fun _ => 0 := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

@[simp] lemma probeWithCharacteristic_cls_castSucc (i : Fin k) :
    (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).cls i.castSucc = TG.cls i := by
  simp [TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic, GroupSystem.appendSingleton]

lemma probeWithCharacteristic_not_sim_castSucc_last (i : Fin k) :
    ¬ (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).sim i.castSucc (Fin.last k) := by
  have hle : TG.cls i ≤ ∑ l : Fin k, TG.cls l :=
    Finset.single_le_sum (f := TG.cls) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlt : TG.cls i < (∑ l : Fin k, TG.cls l) + 1 := by omega
  intro hsim
  simp [GroupSystem.sim, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
    GroupSystem.appendSingleton] at hsim
  omega

lemma probeWithCharacteristic_not_sim_last_castSucc (i : Fin k) :
    ¬ (TG.probeWithCharacteristic (B := B) S ω j hT hfield hL0).sim (Fin.last k) i.castSucc := by
  have hle : TG.cls i ≤ ∑ l : Fin k, TG.cls l :=
    Finset.single_le_sum (f := TG.cls) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlt : TG.cls i < (∑ l : Fin k, TG.cls l) + 1 := by omega
  intro hsim
  simp [GroupSystem.sim, TestGroup.probeWithCharacteristic, TestGroup.appendCharacteristic,
    GroupSystem.appendSingleton] at hsim
  omega

end ProbeWithCharacteristicLemmas

end TestGroup

end Section1
end CoulombR3
