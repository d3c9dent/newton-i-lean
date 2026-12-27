import NewtonI.Kepler.Profile

/-! Newton-I, Proposition (p:binarytransfer). The same constants work
for every comparison and b. The profile is fixed before the continuous
extra matrix is supplied. -/
open MeasureTheory Set Function
open scoped RealInnerProductSpace Classical
open CoulombR3.Section1
namespace NewtonI
open Transfer Linear Binary Pair Kepler
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

namespace Binary
def responseConstant (T H B : ℝ) := Arc.price (Kepler.bound T H) B
def responsePower (T H B : ℝ) :=
  max (exponent (H+B)+1) (degree (responseConstant T H B))
def weight (T : ℝ) (y v : ℝ → R3) (u : ℝ) :=
  if escapes T y v then 1 else 1+(frequency (en 1 y v 0)*Real.sqrt ‖y u‖)⁻¹

lemma constant_one (T H B : ℝ) : 1 ≤ responseConstant T H B := Arc.price_one _ _

namespace Setup
variable {D : Setup} {x : Two} {n : ℕ} {H B b M : ℝ}

theorem signed_transfer_at (g : Gradient D.B H) (h : Survives D n b M x)
    (ho : Orbit D.B.T 1 H (D.y x) (D.u x) 0 (D.F x))
    (τ : ℝ) (valid : escapes D.B.T (D.y x) (D.u x) → Envelope D.B.T b τ (D.y x))
    (hb : 2 ≤ b) (hB : 0 ≤ B) :
    ∃ P : Profile D.B.T b (responseConstant D.B.T H B) (responsePower D.B.T H B),
      P.Ω = weight D.B.T (D.y x) (D.u x) ∧
      P.amp = (if escapes D.B.T (D.y x) (D.u x) then
        Transfer.D b τ (H+B) else fun _ _ => 1) ∧ Robust P (D.relativeSystem g h) B := by
  by_cases he : escapes D.B.T (D.y x) (D.u x)
  · have e := valid he
    have hd : exponent (H+B)+1 ≤ responsePower D.B.T H B := le_max_left _ _
    have hm := constant_one D.B.T H B
    refine ⟨e.padded hm hd,?_,by simp only [he,ite_true]; rfl,e.robust hm hd g.nn hB (fun _ ht => D.Lrel_bound g h ht)⟩
    funext u
    simp only [weight,he,ite_true]
    rfl
  let Q : Arc := ⟨D.B.T,H,frequency (en 1 (D.y x) (D.u x) 0),Kepler.bound D.B.T H,
    D.y x,D.u x,D.F x,regime ho D.B.hT_le_one he⟩
  have hr (u) (hu : u ∈ Q.I) : threshold b ≤ Q.r u := (h.r u hu).le
  have hd : degree (Arc.price Q.K B) ≤ responsePower D.B.T H B := le_max_right _ _
  refine ⟨Q.profile hb hr hd,?_,by simp only [he,ite_false]; rfl,Q.robust hb hr hB hd ?_ ?_⟩
  · funext u
    simp only [weight,he,ite_false]
    rfl
  · intro u hu d
    change ‖(-2:ℝ) • DK (D.y x u) d + D.Jrel x u d - (-2:ℝ) • DK (D.y x u) d‖ ≤ _
    rw [add_sub_cancel_left]
    have hj : ‖D.Jrel x u‖ ≤ H := tideY_bound g hu _ _ _
    exact ((D.Jrel x u).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hj.trans Q.reg.strength) (norm_nonneg _))
  · intro u hu
    exact (D.Lrel_bound g h hu).trans (add_le_add_left Q.reg.strength _)

theorem signed_transfer (g : Gradient D.B H) (h : Survives D n b M x)
    (ho : Orbit D.B.T 1 H (D.y x) (D.u x) 0 (D.F x))
    (hT : D.B.T < 0.089) (hh : H*D.B.T^2 ≤ 1/64) (hb : 2 ≤ b) (hB : 0 ≤ B) :
    ∃ P : Profile D.B.T b (responseConstant D.B.T H B) (responsePower D.B.T H B),
      P.Ω = weight D.B.T (D.y x) (D.u x) ∧ Robust P (D.relativeSystem g h) B := by
  have hh' : ∃ τ, escapes D.B.T (D.y x) (D.u x) → Envelope D.B.T b τ (D.y x) := by
    by_cases he : escapes D.B.T (D.y x) (D.u x)
    · obtain ⟨τ,e⟩ := ho.envelope_of_escapes D.B.hT hT hh hb h.r he
      exact ⟨τ,fun _ => e⟩
    · exact ⟨0,fun h' => False.elim (he h')⟩
  obtain ⟨τ,he⟩ := hh'
  obtain ⟨P,hw,_,hr⟩ := signed_transfer_at g h ho τ he hb hB
  exact ⟨P,hw,hr⟩

end Setup
end Binary

namespace VP.Picard.Initial
variable (I : Initial) {T b M B : ℝ} {n : ℕ}

theorem proposition_binarytransfer (ht : 0 < T) (hT : T ≤ I.T₀) (hn : 0 < n)
    (hb : 2 ≤ b) (hB : 0 ≤ B) (x : Two) :
    let D := I.comparison ht hT hn (by linarith : 0 < b)
    ∀ h : Survives D n b M x,
      ∃ P : Profile T b (responseConstant T I.H B) (responsePower T I.H B),
        P.Ω = Binary.weight T (D.y x) (D.u x) ∧
          Robust P (D.relativeSystem (I.gradient ht hT) h) B := by
  intro D h
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hT 2) I.H_pos.le).trans
    I.quadratic_time
  exact Setup.signed_transfer (I.gradient ht hT) h
    (I.comparison_orbit ht hT hn (by linarith) h) (hT.trans_lt I.T_small) hh hb hB

end VP.Picard.Initial
end
end NewtonI
