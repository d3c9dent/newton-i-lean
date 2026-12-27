import NewtonI.Passage.Envelope

open MeasureTheory Set Filter Function
open scoped Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Passage
open NewtonI Pair Transfer
noncomputable section
set_option maxHeartbeats 900000

namespace Arc
variable (P : Arc) {t : ℝ}

open Weights

/-- Newton-I, l:pulse, on the physical isolated-prefix hypotheses.
The displayed constants are uniform in A₀ and the aggregate depth cutoff.
R is 1 + N^(C_f d_f) + 2 b^(2p) for the physical enhancement.
No endpoint condition is imposed on the minimizing time. -/
structure PulseBounds {a : Parameters} (E : Extra (P.pulse a)) (κ df : ℝ) : Prop where
  q : ∀ t ∈ P.J₀, P.T*P.Q/2 ≤ P.qAt t ∧ P.qAt t ≤ P.C*(1+Real.sqrt P.θ)*P.Q
  speed : ∀ t ∈ P.J₀, ‖P.v t‖ ≤ (3+2*P.H)*P.M*P.Q + 2*P.fall t
  radius : ∀ t ∈ P.J₀, P.radial t ≤ 136*P.r t ∧ P.r t ≤ 12*P.M*P.radial t
  penetration : P.θ ≤ (P.n:ℝ)^df
  shallow_case : E.w ≤ (P.n:ℝ)^(0.1:ℝ) → P.θ ≤ shallow κ P.K P.n
  heights :
    P.Q*P.A ≤ 16*P.C*P.b*(P.pulse a).dStar.mass ∧
    (P.pulse a).dStar.mass ≤ 1728003*P.Q*P.A ∧
    P.A ≤ 32*P.C^2*P.b^2*((P.pulse a).Z*E.w) ∧
    (P.pulse a).Z*E.w ≤ E.R*P.upperC*(P.pulse a).L^2*P.A
  impulse : P.I ≤ 28802*P.Q*min P.θ (Real.sqrt P.θ)
  moment : (∫ t in (0:ℝ)..P.s, |t-P.τ| * P.D t) ≤
      3456002 * min P.θ (1 + max 0 (Real.log P.θ))
  energy : P.p < P.T*P.Q/2 → ∀ t ∈ P.J₀,
    P.Q^2/30 ≤ Pair.energy P.m (P.y t) (P.v t) ∧
    Pair.energy P.m (P.y t) (P.v t) ≤ (P.M*P.Q)^2
  tail : ∀ d : ℝ, 0 < d → (∫ t in P.tail d, P.i t) ≤
      28800 * min (((P.n:ℝ)*P.Q^2*d)⁻¹) (((P.n:ℝ)*d)^((-1:ℝ)/3))

theorem lemma_pulse {a : Parameters} (E : Extra (P.pulse a)) {κ df : ℝ}
    (hb : P.b = (P.n:ℝ)^κ) (hp : 0 ≤ df) (hl : df ≤ κ)
    (hi : P.ImpulseStop E) (hd : P.DepthStop E df)
    (hf : depthFraction κ P.n ≤ 1) (hs : shallow κ P.K P.n ≤ 1) :
    P.PulseBounds E κ df := by
  have h := P.depth E hb hi hd hf hs hp
  exact ⟨fun _ ht => P.speed_scale ht,fun _ ht => P.velocity ht,
    fun _ ht => ⟨P.radial_lower ht,P.radial_upper ht⟩,h,
    fun hw => P.shallow_bound E hb hi hw hf,
    P.k_height E hb h hl,P.impulse_upper,P.pmoment,fun hr _ ht => P.trueH hr ht,
    fun _ he => P.impulsetail he⟩

end Arc

end
end NewtonI.Passage
