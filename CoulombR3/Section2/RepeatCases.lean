import CoulombR3.Section2.RepeatKernel
open MeasureTheory Set
namespace CoulombR3.Section2.Repeat
open CoulombR3.Section1
noncomputable section

structure Peak (N s c C : ℝ) (r : ℝ → ℝ) where
  p : ℝ
  τ : ℝ
  Q : ℝ
  θ : ℝ
  hp : 0 < p
  hQ : 0 < Q
  floor : N ^ (-(1/3:ℝ)) ≤ Q
  nonneg : 0 ≤ θ
  cap : θ ≤ C
  radial : ∀ t ∈ Icc 0 s, c * (p + Q * |t-τ|) ≤ r t
  bound : impulse N s r ≤ C * θ * Q

structure Diffuse (N s z b : ℝ) (r : ℝ → ℝ) : Prop where
  small : impulse N s r ≤ z^2 * N ^ (-(1/3:ℝ))
  total : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Icc 0 s → mass N r B ≤ b⁻¹
  split : mass N r (Icc 0 s) ≤ z ∨
    ∃ τ d : ℝ, 0 ≤ d ∧ d ≤ b^2 ∧ (∀ t ∈ Icc 0 s, |t-τ| ≤ 2) ∧
      mass N r (Icc 0 s \ {t | |t-τ| ≤ d}) ≤ b^5

variable {N K s c C z b : ℝ} {r q : ℝ → ℝ}
theorem impulse_nn (hN : 0 < N) (hr : Regular s r) : 0 ≤ impulse N s r :=
  setIntegral_nonneg measurableSet_Icc fun t ht => by positivity [hr.pos t ht]

variable (hN : 0 < N) (hK : 0 ≤ K) (hs : 0 ≤ s) (hr : Regular s r) (hq : Regular s q)
include hN hK hs hr hq

theorem both (hc : 0 < c) (hC : 1 ≤ C) (F : Peak N s c C r) (G : Peak N s c C q) :
    cost K N s r q ≤ 2*(K/c)*C^(2:ℝ)*(min F.θ G.θ)^(1/4:ℝ) := by
  have h := one hN hK hr hq hs F.hp F.hQ hc F.radial
  have h' := one hN hK hq hr hs G.hp G.hQ hc G.radial
  exact (le_min (cost_le hN hK hr hq F.τ) (symm.le.trans (cost_le hN hK hq hr G.τ))).trans
    (lemma_2_3_mixedpulse_both_isolated (div_nonneg hK hc.le) hC F.hQ G.hQ
      (impulse_nn hN hr) (impulse_nn hN hq) F.nonneg G.nonneg F.bound G.bound F.cap G.cap h h')

theorem single (hc : 0 < c) (hC : 1 ≤ C) (hz : 0 < z) (hz1 : z ≤ 1)
    (F : Peak N s c C r) (G : Diffuse N s z b q) :
    cost K N s r q ≤ K/c*(C+1)*z := by
  have hCp := zero_lt_one.trans_le hC
  have hu := F.hQ
  have hi : impulse N s r ≤ C * C * F.Q :=
    F.bound.trans (by gcongr; exact F.cap)
  have hj := G.small.trans (mul_le_mul_of_nonneg_left F.floor (sq_nonneg z))
  have hsq : Real.sqrt (impulse N s r * impulse N s q) ≤ C*z*F.Q := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(mul_le_mul hi hj (impulse_nn hN hq) (by positivity)).trans_eq (by ring)⟩
  refine (cost_le hN hK hr hq F.τ).trans ((one hN hK hr hq hs F.hp F.hQ hc F.radial).trans ?_)
  rw [div_le_iff₀ hu]
  have hl := hj.trans (mul_le_mul_of_nonneg_right (show z^2 ≤ z by nlinarith) hu.le)
  exact (mul_le_mul_of_nonneg_left (add_le_add hsq hl) (div_nonneg hK hc.le)).trans_eq (by ring)

omit hs in
theorem recent (hb : 0 < b) (hb1 : b ≤ 1) (G : Diffuse N s z b q)
    (F : Diffuse N s z b r) {τ d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ b^2)
    (ht : ∀ t ∈ Icc 0 s, |t-τ| ≤ 2)
    (tail : mass N r (Icc 0 s \ {t | |t-τ| ≤ d}) ≤ b^5) :
    cost K N s r q ≤ 12*K*b := by
  let W := {t : ℝ | |t-τ| ≤ d}
  have hw : MeasurableSet W := measurableSet_le (by fun_prop) measurable_const
  have hi := measurableSet_Icc (a := (0:ℝ)) (b := s)
  refine (window hN hK hr hq hd (pow_pos hb 2) (pow_le_one₀ hb.le hb1) ht).trans ?_
  calc
    _ ≤ d * (2*K * (b⁻¹ + b⁻¹)) + 2*(2*K*(((b^2)^2)⁻¹*b^5+b^2*b⁻¹)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (F.total _ (hi.inter hw) inter_subset_left)
          (G.total _ (hi.inter hw) inter_subset_left)) (by positivity)) hd)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left tail (by positivity))
          (mul_le_mul_of_nonneg_left (G.total _ (hi.diff hw) sdiff_subset) (by positivity)))
          (by positivity)) (by positivity))
    _ ≤ b^2 * (2*K * (b⁻¹ + b⁻¹)) + 2*(2*K*(((b^2)^2)⁻¹*b^5+b^2*b⁻¹)) := by gcongr
    _ = _ := by field_simp; ring

theorem neither (hs1 : s ≤ 1) (hb : 0 < b) (hbz : b ≤ z) (hz : z ≤ 1)
    (F : Diffuse N s z b r) (G : Diffuse N s z b q) :
    cost K N s r q ≤ 12*K*z := by
  have hb1 := hbz.trans hz
  have h := mul_le_mul_of_nonneg_left hbz (show 0 ≤ 12*K by positivity)
  rcases F.split with hf|⟨τ,d,hd,hd',ht,tail⟩
  · rcases G.split with hg|⟨τ,d,hd,hd',ht,tail⟩
    · refine (cost_le hN hK hr hq 0).trans ?_
      have hw : ∀ t ∈ Icc 0 s, |t-(0:ℝ)| ≤ 1 := fun t ht => by
        rw [sub_zero,abs_of_nonneg ht.1]; exact ht.2.trans hs1
      have hh := part hN hK hr hq measurableSet_Icc (Subset.refl _) zero_le_one hw zero_lt_one le_rfl
      simp only [one_pow,inv_one,one_mul] at hh
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hf hg) hK
      exact hh.trans (by nlinarith [mul_nonneg hK (hb.trans_le hbz).le])
    · exact symm.le.trans ((recent hN hK hq hr hb hb1 F G hd hd' ht tail).trans h)
  · exact (recent hN hK hr hq hb hb1 G F hd hd' ht tail).trans h
end
end CoulombR3.Section2.Repeat
