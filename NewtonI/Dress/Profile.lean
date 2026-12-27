import NewtonI.Dress.Response
import NewtonI.Transfer.Profile

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Dress
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical Interval
set_option maxRecDepth 3500
variable {a b t u v r M B p c d ξ : ℝ} {ι : Type} [Fintype ι]

open Transfer Linear
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {T s σ : ℝ} {D : ι → Charge 0 b}
    {S : Linear.System 0 T E} {J : Linear.System 0 b E}
    {k : ℕ} (P : Profile T σ M k)

lemma amp_bound (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : P.amp s t ≤ σ^k := by
  simpa using P.amp_prod ({0} : Finset ℕ) (fun _ => s) (fun _ => t) (fun _ _ => hs)
    (fun _ _ => ht) (by simp)

def multiplier (s t : ℝ) := P.Ω t*P.amp s t

theorem of_profile (hb : b ≤ T) (hm : 1 ≤ M) (hσ : 1 ≤ σ)
    (hd : ∀ s t u, u ∈ uIcc s t → P.amp s u * P.amp u t = P.amp s t)
    (h : Controls P S)
    (hc : ∀ u ∈ Icc 0 b, 2*M*P.Ω u^2 * ‖J.L u-S.L u‖ ≤ total D u) :
    Comparison D S J (multiplier P) (σ^k) := by
  have sub : Icc 0 b ⊆ Icc 0 T := Icc_subset_Icc_right hb
  have one (s) (hs : s ∈ Icc 0 b) (u) (hu : u ∈ Icc 0 b) : 1 ≤ multiplier P s u :=
    one_le_mul_of_one_le_of_one_le (P.lower _ (sub hu)) (P.amp_ge _ (sub hs) _ (sub hu))
  refine ⟨hb,one_le_pow₀ hσ,one,?_,fun _ hs _ ht => h.phase _ (sub hs) _ (sub ht),?_,?_⟩
  · intro s hs u hu
    rw [sq]
    exact mul_le_mul (P.upper _ (sub hu)) (amp_bound P (sub hs) (sub hu))
      (zero_le_one.trans (P.amp_ge _ (sub hs) _ (sub hu))) (zero_le_one.trans (one_le_pow₀ hσ))
  · intro u hu
    apply le_trans _ (hc u hu)
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_pow₀ (P.lower _ (sub hu))))
  intro s hs t ht u hu
  have h₀ := uIcc_subset_Icc hs ht hu
  have hw := zero_le_one.trans (one _ hs _ h₀)
  have ht' := zero_le_one.trans (one _ hs _ ht)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.response u (sub h₀) t (sub ht))
      (by positivity : 0 ≤ 2*multiplier P s u)) (norm_nonneg (J.L u-S.L u))).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hc u h₀)
    (by positivity : 0 ≤ multiplier P s t*|t-u|))
  unfold multiplier
  rw [← hd s t u hu]
  ring

end
end NewtonI.Dress
