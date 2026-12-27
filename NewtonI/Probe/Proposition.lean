import NewtonI.Probe.Admissibility
import NewtonI.Probe.Cost

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600

open Net Physical Occupation
variable {A : Cover.Family} {q : Settings} {K k N : ℕ} {R C c D W u : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample A.D.B A.n Ω}

universe v

lemma Passes.restrict {ω : Ω} (h : Passes S q K R C ω) (hk : k ≤ K) :
    Passes S q k R C ω :=
  fun {_} hk' => h (hk'.trans hk)
lemma Singles.restrict (h : Singles S q K R D) (hk : k ≤ K) :
    Singles S q k R D :=
  fun {_} hk' => h (hk'.trans hk)

/-- Proposition p:test. Constants and the lower threshold for N precede
the choice of sample space, deterministic list, prefix and retained graphs.
The single-characteristic estimate holds even off the good event. -/
theorem proposition_test_uniform (B : NewtonBackground) (M H : ℝ) (hm : 1 ≤ M)
    (q₀ : Settings) (k : ℕ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ q : Settings, q.K = q₀.K → ∀ γ : ℝ, γ < 1/20 → 30*q.κ < γ → ∀ᶠ N : ℕ in atTop,
      ∀ A : Cover.Family, A.n = N → A.D.B = B → A.M = M → A.H = H → A.b = q.b N →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (S : NewtonSample A.D.B A.n Ω),
      (∀ R, Listed N γ R → Singles S q k R D) ∧
      ∀ {m : ℕ}, m ≤ N → ∀ R : Fin m → ℝ, (∀ i, Listed N γ (R i)) →
        High S.P (Real.exp (-((N:ℝ)^γ))) (fun ω => ∀ i, Passes S q k (R i) C ω) := by
  obtain ⟨K,hK,ha,hb⟩ := capacity_exists B M H q₀ k
  obtain ⟨W,net⟩ := uniform K B.L0 M B.Emax B.hL0 (zero_lt_one.trans_le hm) B.hEmax
  obtain ⟨C,c,D,hC,hc,hD,n,h⟩ := fixed.{v} B K
  refine ⟨bound B C D,D,by linarith [capacity B hC.le hD.le],hD,?_⟩
  intro q hK₀ γ hu hk
  rw [← hK₀] at ha hb
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop 1,
    ready_large B M H q hu hk ha hb net,cost_eventual K hC hc net.large hu hk]
    with N hn hN r cost
  intro A hA hB hM hH he Ω _ S
  subst N B
  have := S.hP
  have hf : Tests S K C c D := h A.n hn S
  have ready := r A rfl rfl hM hH he
  refine ⟨fun R hR => Singles.restrict ((ready R hR).single hf) hK,?_⟩
  intro m hm R hR
  have he' := High.all (R:=fun i => Passes S q k (R i) (bound A.D.B C D)) (w:=fun i => probCost A.n K q (R i) W C c)
    (fun i => ((ready (R i) (hR i)).event hC.le hD.le hf).mono
      (fun _ g => Passes.restrict g hK))
  exact he'.relax (split_risk (by exact_mod_cast hN) hm (fun i => cost _ (hR i)))

theorem proposition_test (B : NewtonBackground) (M H : ℝ) (hm : 1 ≤ M)
    (q : Settings) (k : ℕ) {γ : ℝ} (hu : γ < 1/20) (hk : 30*q.κ < γ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Cover.Family, A.n = N → A.D.B = B → A.M = M → A.H = H → A.b = q.b N →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (S : NewtonSample A.D.B A.n Ω),
      (∀ R, Listed N γ R → Singles S q k R D) ∧
      ∀ {m : ℕ}, m ≤ N → ∀ R : Fin m → ℝ, (∀ i, Listed N γ (R i)) →
        High S.P (Real.exp (-((N:ℝ)^γ))) (fun ω => ∀ i, Passes S q k (R i) C ω) := by
  obtain ⟨C,D,hC,hD,h⟩ := proposition_test_uniform.{v} B M H hm q k
  exact ⟨C,D,hC,hD,h q rfl γ hu hk⟩

end
end NewtonI.Probe
