-- Adapted from CoulombR3/Section3/LedgerJoin.lean for the Newton comparison dynamics.
import NewtonI.TwoChords.LedgerPair
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 80000
variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open CoulombR3.Section3.TwoChords.CoreGraph FirstEquality
open NewtonI.Lag
open CoulombR3.Section3.Lag (Circuit box content box_mem box_m ball_eq box_eq sphere)

variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

def joint (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V)
    (P : V → PhasePoint) (x u v : V) :=
  ∫⁻ z₀, M.mark B G S (L₁.lines (update P x z₀)) s(x,u) *
    M.mark B G S (L₁.lines (update P x z₀)) s(x,v)

def two (M : Model V) := ENNReal.ofReal (kernelFactor (2*M.C))

def rad (M : Model V) (x u v : V) := M.width M.gain s(x,u) s(x,v)
lemma rad_pos (M : Model V) (x u v : V) : 0 < M.rad x u v :=
  M.rp.trans_le (M.width_ge ..)

lemma rad_symm (M : Model V) (x u v : V) : M.rad x v u = M.rad x u v := by
  unfold rad width sharp scale
  split <;> exact congrArg (max M.R) (max_comm _ _)

lemma choose_radius (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (l : M.rate s(x,v) ≤ M.rate s(x,u)) :
    ∃ d, Radius M.b M.R (M.p s(x,u)) (M.q s(x,u)) (M.p s(x,v)) (M.q s(x,v))
      d (M.rate s(x,v)) (M.rad x u v) (M.rate s(x,v)) := by
  cases h : M.gain
  · simp only [rad,width,rate,h,Bool.false_eq_true,↓reduceIte]
    exact ⟨_,base_scale M.cut (M.ranges ..) (r.2.1 _ hx _ _ a c n)⟩
  · simp only [rad,width,rate,h,↓reduceIte] at l ⊢
    exact ⟨_,speed_scale M.cut (M.ranges ..) (r.2.2 h _ _ c) l⟩

lemma joint_small (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (l : M.rate s(x,v) ≤ M.rate s(x,u))
    (mj : MeasurableSet J) (sub : J ⊆ B.interval)
    (fits : ∀ z₀, M.sheet L₁ G S P x z₀ ⊆ J) :
    M.joint L₁ G S P x u v ≤ M.two * ENNReal.ofReal (M.rate s(x,v)) *
      peak J M.b (M.rad x u v) (L₁.lines P u) (L₁.lines P v) := by
  obtain ⟨d,w⟩ := choose_radius r hx a c n l
  unfold joint two
  simp_rw [mark_eq (fits _)]
  rw [← ENNReal.ofReal_mul (kn (by have := M.cp; positivity))]
  refine path_bound (M.ranges ..) w M.cp (M.factor_m ..) (M.factor_m ..)
    mj sub ?_ (fun _ _ _ _ _ h k => travel r hx a c h k) M.cut.pos
  intro z₀ t t'
  unfold weightPair
  rw [ENNReal.ofReal_mul (by have := M.pp s(x,u); have := M.qp s(x,u); positivity)]
  exact mul_le_mul' (M.factor_le ..) (M.factor_le ..)

lemma joint_le (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (mj : MeasurableSet J) (sub : J ⊆ B.interval)
    (fits : ∀ z₀, M.sheet L₁ G S P x z₀ ⊆ J) :
    M.joint L₁ G S P x u v ≤ M.two * ENNReal.ofReal (M.rate s(x,u)) *
      peak J M.b (M.rad x u v) (L₁.lines P u) (L₁.lines P v) := by
  rcases le_total (M.rate s(x,u)) (M.rate s(x,v)) with i|i
  · have w := joint_small r hx c a n.symm i mj sub fits
    rw [rad_symm,peak,BTest_comm] at w
    have e : M.joint L₁ G S P x u v = M.joint L₁ G S P x v u :=
      lintegral_congr fun _ => mul_comm _ _
    rw [e]
    exact w
  exact (joint_small r hx a c n i mj sub fits).trans
    (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal i)) le_rfl)

lemma joint_cap (r : M.ready L₁ G S) (hx : x ∈ S)
    (a : G.Adj x u) (c : G.Adj x v) (n : u ≠ v)
    (keep : ∀ z₀, ∀ t ∈ M.sheet L₁ G S P x z₀,
      M.cap B (L₁.lines P u) (L₁.lines P v) t α) :
    M.joint L₁ G S P x u v ≤ M.two * ENNReal.ofReal (M.rate s(x,u)) * α := by
  refine (joint_le r hx a c n (accepted_m B _ _ M.b (M.rad x u v) α)
    inter_subset_left ?_).trans (mul_le_mul' le_rfl (peak_cap inter_subset_left
      (fun _ h => h.2)))
  exact fun z₀ t h => ⟨h.1,keep z₀ t h _ _ _⟩

end Model

end
end NewtonI.TwoChords
