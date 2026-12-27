import CoulombR3.Section2.PulseJoined
import CoulombR3.Section2.HardPredictScales
open MeasureTheory Set Filter
open scoped Interval ENNReal
namespace CoulombR3.Section2
open CoulombR3.Section1
noncomputable section
variable {n : ℕ} {P : GroupSystem n}

def pinV (e : LocalEdge P) (t : ℝ) := P.vRel e.left e.right (max t 0)
def pinY (e : LocalEdge P) (t : ℝ) :=
  P.x e.left (max t 0) - P.x e.right (max t 0) + (t - max t 0) • pinV e t

theorem pin_return (e : LocalEdge P) (t : ℝ) :
    pinY e t + (max t 0 - t) • pinV e t =
      P.x e.left (max t 0) - P.x e.right (max t 0) := by
  unfold pinY
  rw [add_assoc,← add_smul,show t - max t 0 + (max t 0 - t) = 0 by ring,zero_smul,add_zero]

set_option maxHeartbeats 3000000 in
theorem hardpredict_physical (B : ExtendedBackground) (β : ℝ) {A₀ C₇ : ℝ}
    (ha : 0 < A₀) (h7 : 0 ≤ C₇) :
    ∃ ε R₀ Cq : ℝ, 0 < ε ∧ 1 ≤ R₀ ∧ 1 ≤ Cq ∧ ∃ N₀ : ℝ,
      ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
        {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
        {P : GroupSystem N} (hP : IsPhysicalSystem B.toVlasovBackground S ω s P)
        {G : SimpleGraph (Fin N)},
        (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
          FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
        ∀ e : LocalEdge P, e.IsolatedAtSpeed B.toVlasovBackground ε →
          ∀ τ ∈ Icc 0 P.t₁, (∀ t ∈ Icc 0 P.t₁, P.r e.left e.right τ ≤ P.r e.left e.right t) →
          N₀ ≤ P.N → P.N ^ (7/10:ℝ) < (e.omega B.T B.Tbar A₀).real univ →
          (∀ u ∈ Icc 0 P.t₁, ‖localPairCorrection B.toVlasovBackground P e.left e.right u‖ ≤
            P.N ^ (-(3/10:ℝ))) →
          ∀ t ∈ Icc (-B.Tbar) P.t₁,
          P.r e.left e.right (max t 0) ≤ C₇ * P.r e.left e.right τ →
          let a := max t 0
          e.initialScale / Cq ≤ P.qScale e.left e.right a ∧
          P.qScale e.left e.right a ≤ Cq * e.initialScale ∧
          ‖pinY e t‖ + ‖pinV e t‖ ≤ 2 * R₀ * Cq * e.initialScale ∧
          let C₁ := 1 + 6 * (R₀ * Cq) ^ 2
          let c₁ := (16 * Cq ^ 2)⁻¹
          let H := P.N ^ (-(1 / 4 : ℝ))
          ∃ Z : KeplerSolution, Z.T = B.T ∧ Z.N = P.N ∧ Z.z a = (pinY e t + (a-t) • pinV e t) ∧ Z.v a = pinV e t ∧
            (∫ t in (0 : ℝ)..B.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ C₁ * e.initialScale ∧
            (∫ t in (0 : ℝ)..P.t₁, P.N⁻¹ * ‖coulombK ((P.x e.left t - P.x e.right t)) - coulombK (Z.z t)‖) ≤
              P.N ^ (-(1 / 8 : ℝ)) ∧
            (a + H ≤ B.T →
              (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a + H)‖ ∧
              (∫ t in (a + H)..B.T, (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) ∧
            (H ≤ a →
              (c₁ / (4 * C₁)) * e.initialScale ≤ ‖Z.v (a - H)‖ ∧
              (∫ t in (0 : ℝ)..(a - H), (Z.N * ‖Z.z t‖ ^ 2)⁻¹) ≤ (2 * C₁ / c₁) ^ 2 * H) := by
  obtain ⟨ε,c,C,Cq,Θ,hε,hc,hC,hCq,hΘ,prof⟩ := pulse_minimum_profile B β
  obtain ⟨R,_,hR,_,_,raw⟩ := localPair_profile_bounds B.toVlasovBackground β
  let W := (Cq / c) ^ 2 + (2 / B.T) * (2 / c ^ 2) * R +
        (Cq * (1 + Real.log Cq) ^ 2) * (c ^ 3)⁻¹ * (2 + Real.log Cq) ^ 2
  have hW : 0 < W := by unfold W; positivity [B.hT]
  obtain ⟨N₀,predict⟩ := hardpredict_from_weight (R := R) B.hT ha hW hΘ.le hc hC hCq
    B.hL0 h7 hR
  refine ⟨ε,R,Cq,hε,hR,hCq,max 3 N₀,?_⟩
  intro N Ω _ S ω s P hP G groups e he τ hτ hmin hn hw hg t ht hpin a
  obtain ⟨F,hτ',hQ,hfc,hfC,hfq,hθ⟩ := prof hP groups e he τ hτ hmin
  have hs := hP.2.2.2.1
  have hsT := hs.le.trans hP.2.1
  have hN3 := (le_max_left ..).trans hn
  have hpos : 0 ≤ P.t₁ := hτ.1.trans hτ.2
  have hat : a ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 hpos⟩
  have hr := (raw hP groups _ _ e.property.2.2).1
  have hp : F.p ≤ R := by
    have h := hr _ F.htau
    exact le_trans (le_trans (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (by positivity))) h
  have hq := F.hq a hat
  rw [hQ,hfq] at hq
  refine ⟨hq.1,hq.2,?_,?_⟩
  · let X := P.r e.left e.right a + ‖P.vRel e.left e.right a‖
    have hx : X ≤ R * P.qScale e.left e.right a := by
      unfold GroupSystem.qScale
      rw [mul_min_of_nonneg _ _ (zero_le_one.trans hR)]
      have hle : X ≤ X + (Real.sqrt (P.N * P.r e.left e.right a))⁻¹ :=
        le_add_of_nonneg_right (by positivity)
      exact le_min (by rw [mul_one]; exact hle.trans (hr a hat))
        (hle.trans (le_mul_of_one_le_left ((show 0 ≤ X by unfold X GroupSystem.r; positivity).trans hle) hR))
    have hd : |t-a| ≤ 1 := by
      unfold a
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
        exact max_le (by linarith) (by linarith [ht.1,B.hTbar_le,B.hT_le_one])
      · linarith [le_max_left t (0:ℝ)]
    have hv : ‖(t-a) • pinV e t‖ ≤ ‖pinV e t‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hd
    have hy : ‖pinY e t‖ ≤ P.r e.left e.right a + ‖pinV e t‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl hv)
    have hx' := hx.trans (mul_le_mul_of_nonneg_left hq.2 (zero_le_one.trans hR))
    change P.r e.left e.right a + ‖pinV e t‖ ≤ _ at hx'
    nlinarith [show 0 ≤ P.r e.left e.right a from norm_nonneg _]
  · obtain ⟨u,hu,hu'⟩ := he
    have hqu := P.qScale_pos_of_r_pos (F.hsep u hu)
    let Z := physicalIsolatedPair hP e hqu hε.le (by simpa only [hs] using hu')
    rw [LocalEdge.omega,P.pulseWeightMeasure_real_univ e.left e.right F.h0 F.hsim F.hsep
      B.hT B.hTbar ha hN3 hsT] at hw
    have hpin' : P.r e.left e.right a ≤ C₇ * F.p := by
      unfold PulseProfile.p
      rwa [hτ']
    have pred := predict F Z ((le_max_right ..).trans hn) hN3 hP.2.1
      (hP.2.1.trans B.hT_le_one) hs.symm rfl rfl hfc hfC hfq hp le_rfl hθ hw
      (fun _ _ => rfl) (fun v hv => hg v (hs.symm ▸ hv)) a (show a ∈ Icc 0 s from hs ▸ hat) rfl (hr a hat) hpin'
    rw [hQ] at pred
    rw [show a = max t 0 from rfl, pin_return,hs]
    exact pred
end
end CoulombR3.Section2
