import NewtonI.Conclusion.Event

/-!
# The short-time Newtonian mean-field limit with independent initial data

Theorem A for the attractive inverse-square force. The initial distribution
is the unconditioned product of a smooth compactly supported density.
All constants, including the particle threshold, are independent of k and z.
-/

open Set Filter MeasureTheory Function
open scoped Classical Topology ENNReal
namespace NewtonI
open CoulombR3.Section1 Particles Transport VP.Picard Extreme
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 3000

/-- **Theorem A (Independent physical phases).**
The characteristic flow and distribution are constructed from the given
density on the explicit time interval. Failure is included in the path error
and recorded as a cemetery state in both finite-dimensional laws. -/
theorem theorem_A (I : Initial) {T ε : ℝ}
    (ht : 0 < T) (hT : T ≤ I.T₀) (he : 0 < ε) (hu : ε < 1/12) :
    let F := I.ref ht hT
    ∃ c d C : ℝ, 0 < c ∧ 0 < d ∧ 0 < C ∧
      (∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ hn : 0 < n,
        (∃ G : Set (State n), MeasurableSet G ∧ SymmetricEvent G ∧
          1 - C*(n:ℝ)^(-d) ≤ (I.iid n).real G ∧
          ∀ x ∈ G, ENNReal.ofReal T < lifetime x ∧ F.labelMean hn x ≤ (n:ℝ)^(-1+ε) ∧
            AtScale c C n (empirical hn (paths hn T x)) F.pathMeasure ∧
            ((n:ℝ)*pmin T x)⁻¹ + (vmax T x)^2 ≤ (n:ℝ)^ε ∧
            ∀ t ∈ Icc 0 T,
              AtScale c C n (empirical hn (euclidean ∘ evolve t x)) (F.euclideanLaw t) ∧
              |kinetic (evolve t x) - F.kin t| + |potential (evolve t x) - F.pot t| ≤
                (n:ℝ)^(-(1/2)+ε)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ hkn : k ≤ n,
          I.marginalTV hn hkn T ≤ C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-1/2+ε/2))) ∧
        ∀ z ≥ (1:ℝ),
          (I.iid n).real {x | lifetime x ≤ ENNReal.ofReal T} +
          (I.iid n).real {x | ENNReal.ofReal T < lifetime x ∧
            (z < ((n:ℝ)*pmin T x)⁻¹ ∨ z < (vmax T x)^2)} ≤ C*(n:ℝ)^(-d)+C/z) ∧
      (∀ k, (∀ r > 0, Tendsto (F.pathFailure I.μ k r) atTop (𝓝 0)) ∧
        Tendsto (F.pathSequence I.μ k) atTop (𝓝 (F.target k))) ∧
      ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → ∀ hkn : k ≤ n, ∀ hn : 0 < n,
        tv (I.pathLaw hn ht.le hkn) (F.referenceLaw k) = 1 := by
  intro F
  obtain ⟨L,δ,_,p,a,b,g,j⟩ := Rates.limits_and_tv I ht hT he hu
  obtain ⟨D,η,K,q,r,_,u⟩ := Extreme.estimates I ht hT he
  obtain ⟨C,hC,hL,hV,hW,hD,hK,hS⟩ := Conclusion.constants I ht hT L K D
  let d := min (min δ ε) η
  have h₁ : d ≤ min δ ε := min_le_left ..
  have h₂ : d ≤ η := min_le_right ..
  refine ⟨F.low,d,C,F.low_pos,lt_min (lt_min p he) r,hC,?_,g,j⟩
  obtain ⟨N₀,h⟩ := eventually_atTop.mp (a.and (b.and u))
  refine ⟨max N₀ 2,le_max_right ..,?_⟩
  intro n hn₀ hn
  obtain ⟨a₁,b₁,U,m,v,w,t⟩ := h n ((le_max_left ..).trans hn₀)
  obtain ⟨_,_,l,z⟩ := a₁ hn
  refine ⟨Conclusion.both I ht hT hn m v w l q hW hS h₁ h₂ z,?_,?_⟩
  · intro k hk kn
    exact (b₁ hn k hk kn).trans (add_le_add
      (Conclusion.mono_rate hn (h₁.trans (min_le_left ..)) hL hC.le)
      (mul_le_mul_of_nonneg_right hV (Real.sqrt_nonneg _)))
  intro z hz
  have pos := zero_lt_one.trans_le hz
  exact (Conclusion.joint_loss (μ:=I.iid n) w ((le_max_right ..).trans hn₀) ht.le z).trans
    (add_le_add (v.trans (Conclusion.mono_rate hn h₂ hD hC.le))
      ((t z pos).trans (div_le_div_of_nonneg_right hK pos.le)))

end
end NewtonI
