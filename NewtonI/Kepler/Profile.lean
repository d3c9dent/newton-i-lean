import NewtonI.Kepler.Impulse
import NewtonI.Transfer.Robust
import NewtonI.Transfer.Centre

/-! Transfer profiles for bounded and large negative energy. All
constants are fixed by the time window, tides and perturbation bound. -/
open MeasureTheory Set Function
open scoped RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Kepler.Arc
open Linear Transfer Pair
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 8192
variable (P : Arc) {b B : ℝ} {p : ℕ}

def mass (K : ℝ) := 2+4*span K
def price (K B : ℝ) :=
  max (max (K+B) (mass K)) ((cost K+1)*Real.exp ((cost K+1)*B*mass K))
lemma price_one (K B : ℝ) : 1 ≤ price K B := by
  apply le_trans _ ((le_max_right (K+B) (mass K)).trans (le_max_left _ _))
  unfold mass span
  linarith [show 0 ≤ (16*K^2)^3 by positivity]
lemma price_mass (K B : ℝ) : mass K ≤ price K B :=
  (le_max_right _ _).trans (le_max_left _ _)
lemma price_add (K B : ℝ) : K+B ≤ price K B :=
  (le_max_left _ _).trans (le_max_left _ _)

def profile (hb : 2 ≤ b) (hr : ∀ t ∈ P.I, Binary.threshold b ≤ P.r t)
    (hp : degree (price P.K B) ≤ p) : Profile P.T b (price P.K B) p where
  Ω := P.ω
  amp _ _ := 1
  cont := P.cω
  lower _ := P.ω_one
  upper t ht := (P.ω_bound hb (hr t ht) ht).trans
    (pow_le_pow_right₀ (by linarith) ((degree_ge _).trans hp))
  square := P.ω_integral.trans (price_mass _ _)
  amp_ge _ _ _ _ := le_rfl
  amp_symm _ _ := rfl
  amp_prod _ _ _ _ _ _ := by
    simp only [Finset.prod_const_one]
    exact one_le_pow₀ (by linarith : 1 ≤ b)
  alternative := Or.inr (fun _ _ => rfl)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

theorem stable {S : Linear.System 0 P.T E}
    (hb : 2 ≤ b) (hr : ∀ t ∈ P.I, Binary.threshold b ≤ P.r t)
    (hB : 0 ≤ B) (hp : degree (price P.K B) ≤ p)
    (hw : Weighted S P.ω (cost P.K+1))
    (hl : ∀ t ∈ P.I, ‖S.L t‖ ≤ P.K + 4/‖P.y t‖^3) :
    Stable (P.profile hb hr hp) S B := by
  apply stable_of_added _ hB
  intro L hc hL
  have ha := hw.perturb L hc hB (M:=mass P.K) P.ω_integral hL
  have hd : (cost P.K+1)*Real.exp ((cost P.K+1)*B*mass P.K) ≤ price P.K B :=
    le_max_right _ _
  constructor
  · intro s hs t ht
    apply (ha.op hs ht).trans
    change _ ≤ price P.K B * |t-s| * P.ω t * P.ω s * 1
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _)) (P.ω_pos ht).le) (P.ω_pos hs).le
  · intro s hs t ht
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ b) hp)
    refine ha.polynomial (y:=P.y) hb hd (fun u hu => P.ω_bound hb (hr u hu) hu) hr ?_ hs ht
    exact fun u hu => (perturbed_coefficient hl hc hL u hu).trans
      (add_le_add_left (price_add _ _) _)
end

variable {R : Linear.System 0 P.T R3}

theorem weighted (hw : ∀ t ∈ P.I, ∀ d, ‖R.L t d - (-2:ℝ) • DK (P.y t) d‖ ≤ P.K*‖d‖) :
    Weighted R P.ω (cost P.K) := by
  refine ⟨P.short,P.cost_pos.le,P.cω,fun _ => P.ω_one,?_⟩
  intro s hs t ht z
  let V : Variation P := {
    d := R.X s (0,z)
    e := R.V s (0,z)
    G := fun t => R.L t (R.X s (0,z) t) - (-2:ℝ) • DK (P.y t) (R.X s (0,z) t)
    s := s
    start := hs
    drive := fun t hu => hw t hu _
    pos := fun _ => R.DX s (0,z)
    vel := fun _ hu => by rw [add_sub_cancel]; exact R.DV s (0,z) hu }
  have hh := V.impulse (R.pos_start hs (0,z)) ht
  change ‖R.response t s z‖ ≤ cost P.K * |t-s| * P.ω t * P.ω s * ‖R.V s (0,z) s‖ at hh
  rwa [R.vel_start hs] at hh

theorem robust (hb : 2 ≤ b) (hr : ∀ t ∈ P.I, Binary.threshold b ≤ P.r t)
    (hB : 0 ≤ B) (hp : degree (price P.K B) ≤ p)
    (hw : ∀ t ∈ P.I, ∀ d, ‖R.L t d - (-2:ℝ) • DK (P.y t) d‖ ≤ P.K*‖d‖)
    (hl : ∀ t ∈ P.I, ‖R.L t‖ ≤ P.K + 4/‖P.y t‖^3) :
    Robust (P.profile hb hr hp) R B := by
  have w := P.weighted hw
  have h := P.cost_pos
  refine ⟨P.stable hb hr hB hp ⟨P.short,by positivity,w.cont,w.one,?_⟩ hl,
    P.stable hb hr hB hp w.centre (fun u hu => (R.centre_le u).trans (hl u hu))⟩
  intro s hs t ht z
  have hs' := P.ω_pos hs
  have ht' := P.ω_pos ht
  apply (w.impulse s hs t ht z).trans
  linarith only [show 0 ≤ |t-s| * P.ω t * P.ω s * ‖z‖ by positivity]

end
end NewtonI.Kepler.Arc
