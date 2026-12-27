import Mathlib
/-!
# Local convergence of volume-preserving steps

Each exact trajectory supplies its own radius of local Lipschitz control.
Constants need not be uniform over the surviving domain. We use a uniform
grid, first-order consistency, and the continuity modulus along that
single trajectory. This applies as well to a time-dependent force.
-/
open MeasureTheory Set Filter Metric Function
open scoped Topology
namespace NewtonI.Volume
noncomputable section
set_option maxHeartbeats 900000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : ℝ} {F : ℝ → E → E} {z : ℝ → E}

/-- Conditions that only concern a neighbourhood of the given solution. -/
structure Curve (T : ℝ) (F : ℝ → E → E) (z : ℝ → E) : Prop where
  deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (F t (z t)) (Icc 0 T) t
  cont : ContinuousOn (fun t => F t (z t)) (Icc 0 T)
  lip : ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖x-z t‖ ≤ r →
    ‖F t x - F t (z t)‖ ≤ L * ‖x-z t‖

def Consistent (F : ℝ → E → E) (S : ℝ → ℝ → E → E) : Prop :=
  ∀ t h : ℝ, ∀ x, ‖S t h x - (x + h • F t x)‖ ≤ h^2 * ‖F t x‖

theorem Curve.remainder (c : Curve T F z) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+h ≤ T → h < δ →
      ‖z t + h • F t (z t) - z (t+h)‖ ≤ ε * h := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c.cont) ε he
  refine ⟨δ,hδ,?_⟩
  intro t h ht hh hb hd
  let J := Icc t (t+h)
  have hs : J ⊆ Icc 0 T := Icc_subset_Icc ht hb
  let f (s : ℝ) := z s - s • F t (z t)
  have a : t ∈ J := ⟨le_rfl,by linarith⟩
  have b : t+h ∈ J := ⟨by linarith,le_rfl⟩
  have H (s) (h' : s ∈ J) :
      HasDerivWithinAt f (F s (z s) - F t (z t)) J s := by
    have hD := ((hasDerivAt_id' s).smul_const (F t (z t))).hasDerivWithinAt (s:=J)
    rw [one_smul] at hD
    exact ((c.deriv s (hs h')).mono hs).sub hD
  have hE (s) (h' : s ∈ J) : ‖F s (z s) - F t (z t)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hu s (hs h') t (hs a) (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h'.1)]
      linarith [h'.2])).le
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le H hE (convex_Icc ..) a b
  rw [add_sub_cancel_left, Real.norm_of_nonneg hh] at k
  rw [show z t + h • F t (z t) - z (t+h) = f t - f (t+h) by
    unfold f; rw [add_smul]; abel,norm_sub_rev]
  exact k

variable {S : ℝ → ℝ → E → E}

lemma Consistent.bound (hs : Consistent F S)
    {t h L ε : ℝ} {x p q : E}
    (hh : 0 ≤ h) (hl : ‖F t x - F t p‖ ≤ L*‖x-p‖)
    (ha : h*‖F t x‖ ≤ ε/2) (hr : ‖p + h • F t p - q‖ ≤ ε/2 * h) :
    ‖S t h x - q‖ ≤ (1+h*L)*‖x-p‖ + ε*h := by
  have ht := dist_triangle (S t h x) (x+h • F t x) q
  have hs' := dist_triangle (x+h • F t x) (p+h • F t p) q
  simp only [dist_eq_norm] at ht hs'
  have hu : ‖x + h • F t x - (p + h • F t p)‖ ≤ ‖x-p‖ + h * (L*‖x-p‖) := by
    rw [add_sub_add_comm,← smul_sub]
    exact (norm_add_le ..).trans (by rw [norm_smul,Real.norm_of_nonneg hh]; gcongr)
  linarith [hs t h x,mul_le_mul_of_nonneg_left ha hh]

/-- Uniform mesh with step h. -/
def approx (S : ℝ → ℝ → E → E) (h : ℝ) (x : E) : ℕ → E
  | 0 => x
  | k+1 => S (k*h) h (approx S h x k)

lemma propagate {t h L ε e : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (he : 0 ≤ ε) (hb : e ≤ ε*t*Real.exp (L*t)) :
    (1+h*L)*e + ε*h ≤ ε*(t+h)*Real.exp (L*(t+h)) := by
  have ha : 1+h*L ≤ Real.exp (L*h) := by
    rw [add_comm, mul_comm h]
    exact Real.add_one_le_exp _
  calc
    _ ≤ Real.exp (L*h)*(ε*t*Real.exp (L*t)) + ε*h := by
      exact add_le_add_left (mul_le_mul_of_nonneg_left hb (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right ha (by positivity))) _
    _ ≤ Real.exp (L*h)*(ε*t*Real.exp (L*t)) + ε*h*Real.exp (L*(t+h)) := by
      apply add_le_add_right
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    _ = _ := by rw [mul_add L,Real.exp_add]; ring

lemma Curve.uniform_error (c : Curve T F z) (hs : Consistent F S) (ht : 0 ≤ T)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h < δ → ∀ k : ℕ, k*h ≤ T →
      ‖approx S h (z 0) k - z (k*h)‖ < ε := by
  obtain ⟨r,L,hr,hL,hl⟩ := c.lip
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c.cont
  let B := |M| + L*r + 1
  have hB : 0 < B := by unfold B; positivity
  let a := min r ε / ((T+1)*Real.exp (L*T))
  have ha : 0 < a := by unfold a; positivity
  have cost (t : ℝ) (ht' : 0 ≤ t) (h : t ≤ T) :
      a*t*Real.exp (L*t) < min r ε := by
    calc
      _ ≤ a*t*Real.exp (L*T) := by gcongr
      _ < a*(T+1)*Real.exp (L*T) := by gcongr; linarith
      _ = _ := by unfold a; field_simp
  obtain ⟨δ,hδ,hrem⟩ := c.remainder (half_pos ha)
  refine ⟨min δ (a/2/B),by positivity,?_⟩
  intro h hh hd
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  have step (k : ℕ) (hk : k*h ≤ T) :
      ‖approx S h (z 0) k - z (k*h)‖ ≤ a*(k*h)*Real.exp (L*(k*h)) := by
    induction k with
    | zero => simp [approx]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hk ⊢
      have hk' : (k:ℝ)*h ≤ T := by linarith
      have ht' : 0 ≤ (k:ℝ)*h := by positivity
      let x := approx S h (z 0) k
      have hx : ‖x-z (k*h)‖ ≤ r := (ih hk').trans
        ((cost _ ht' hk').le.trans (min_le_left ..))
      have hh' := hl _ ⟨ht',hk'⟩ x hx
      have hxx : ‖F (k*h) x‖ ≤ B := by
        refine (norm_le_norm_add_norm_sub' _ (F (k*h) (z (k*h)))).trans ?_
        unfold B
        linarith [hM _ ⟨ht',hk'⟩,le_abs_self M,mul_le_mul_of_nonneg_left hx hL]
      exact (hs.bound hh hh' ((mul_le_mul_of_nonneg_left hxx hh).trans
        ((lt_div_iff₀ hB).mp hd₂).le) (hrem _ _ ht' hh hk hd₁)).trans
        (propagate ht' hh hL ha.le (ih hk'))
  intro k hk
  exact (step k hk).trans_lt ((cost _ (by positivity) hk).trans_le (min_le_right ..))

theorem Curve.limit (c : Curve T F z) (hs : Consistent F S) (ht : 0 ≤ T) :
    Tendsto (fun n : ℕ => approx S (T/n) (z 0) n) atTop (𝓝 (z T)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hδ,h⟩ := c.uniform_error hs ht he
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat T).eventually (gt_mem_nhds hδ)] with n hn hn'
  have heq : (n:ℝ)*(T/n) = T := by
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
  have k := h (T/n) (by positivity) hn' n heq.le
  rwa [dist_eq_norm,← show z ((n:ℝ)*(T/n)) = z T from congrArg z heq]

end
end NewtonI.Volume
