import NewtonI.Transfer.Augment

/-! Newton-I p:binarytransfer for the far and high positive-energy
regimes, specialized to the comparison from l:binaryvolume. -/
open MeasureTheory Set Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI
open Linear Binary Pair Transfer
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8192

variable {n : ℕ} {T b M H : ℝ} {y v F : ℝ → R3}

def escapes (T : ℝ) (y v : ℝ → R3) := Far T y v ∨ largeEnergy T ≤ en 1 y v 0

theorem Pair.Orbit.envelope_of_escapes (o : Orbit T 1 H y v 0 F) (ht : 0 < T)
    (hT : T < 0.089) (hh : H*T^2 ≤ 1/64) (hb : 2 ≤ b)
    (hr : ∀ t ∈ Icc 0 T, threshold b < ‖y t‖) (h : escapes T y v) :
    ∃ τ, Envelope T b τ y := by
  have hu : T ≤ 1 := by linarith
  by_cases hf : Far T y v
  · refine ⟨0,far_envelope hb ht.le hu ?_⟩
    intro t hv
    linarith [hf.1,(o.far hT hh hf.1 hf.2 hv).1]
  obtain ⟨a,τ,_,_,he⟩ := o.fast ht hu hh hf (h.resolve_left hf)
  exact ⟨τ,fast_envelope hb hu he (fun t ht' => (hr t ht').le)⟩

namespace Binary.Setup
variable {D : Setup} {x : Two}

theorem escape_control (g : Gradient D.B H) (h : Survives D n b M x)
    (hT : D.B.T < 0.089) (hh : H*D.B.T^2 ≤ 1/64) (hb : 2 ≤ b)
    (he : escapes D.B.T (D.y x) (D.u x)) :
    ∃ P : Profile D.B.T b 1 (exponent H + 1), Augmented P (D.relativeSystem g h) := by
  have ho : Orbit D.B.T 1 H (D.y x) (D.u x) 0 (D.F x) := by
    refine ⟨D.B.hT.le,one_pos,g.nn,h.orbit.pos,h.orbit.dy,h.orbit.du,h.orbit.cg,h.orbit.cF,?_⟩
    intro t ht
    rw [D.F_eq,norm_smul,y,relX,norm_smul,mul_left_comm H]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun p _ => (g.de t ht p).hasFDerivWithinAt) (fun p _ => g.bd t ht p) (mem_univ _) (mem_univ _)
  obtain ⟨τ,e⟩ := ho.envelope_of_escapes D.B.hT hT hh hb h.r he
  exact ⟨e.profile H,e.augmented _ g.nn (fun _ ht => D.Lrel_bound g h ht)⟩

end Binary.Setup

namespace VP.Picard.Initial
variable (I : Initial) (ht : 0 < T) (hT : T ≤ I.T₀)
theorem escape_transfer (hn : 0 < n) (hb : 2 ≤ b) (x : Two) :
    let D := I.comparison ht hT hn (by linarith : 0 < b)
    ∀ h : Survives D n b M x, escapes T (D.y x) (D.u x) →
      ∃ P : Profile T b 1 (exponent I.H + 1),
        Augmented P (D.relativeSystem (I.gradient ht hT) h) := by
  intro D h he
  have hm := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hT 2) I.H_pos.le).trans
    I.quadratic_time
  exact Setup.escape_control (I.gradient ht hT) h (hT.trans_lt I.T_small) hm hb he

end VP.Picard.Initial
end
end NewtonI
