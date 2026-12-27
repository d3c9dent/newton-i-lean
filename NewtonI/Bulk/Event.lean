import NewtonI.Bulk.Proposition

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Bulk
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} {q : Settings} {n : ℕ} {t u p d U C D G L h ρ : ℝ}

open Physical.Trial
universe v

/-- Only the prefix tests already in force before p:bulk. -/
def Works {Ω : Type v} [MeasurableSpace Ω] (S : NewtonSample A.D.B A.n Ω)
    (q : Settings) (G C : ℝ) (ω : Ω) : Prop :=
  ∀ R : Trial A, R.q = q → (∀ i, R.P.x i = S.Z i ω) → R.Stopped → R.trees R.q.β →
    R.arms G → R.BulkBounds G C

theorem event (B : NewtonBackground) (M H : ℝ) (hm : 1 ≤ M)
    (q₀ : Settings) (G : ℝ) (hg : 0 ≤ G) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ q : Settings, q.K = q₀.K →
    (∃ p p₁, q.Fits p p₁) → 202*q.κ < q.β/4 → Large q.K H M G C D q.C₁ →
    ∀ᶠ N : ℕ in atTop, ∀ A : Cover.Family, A.n = N → A.D.B = B →
      A.M = M → A.H = H → A.b = q.b N →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (S : NewtonSample A.D.B A.n Ω),
        High S.P (Real.exp (-((N:ℝ)^q.γ))) (Works (A:=A) S q G C) := by
  obtain ⟨C,D,hc,hd,hp⟩ := Probe.proposition_test_uniform.{v} B M H hm q₀ q₀.K
  refine ⟨C,D,hc,hd,?_⟩
  rintro q he ⟨p,p₁,hf⟩ hk hl
  have hκ : 30*q.κ < q.γ := by unfold Settings.β at hk; linarith [q.hk]
  filter_upwards [hp q he q.γ (gamma_small q) hκ,trace_eventual q H M B.Emax hf,
    size_eventual q B.hL0 G hk,eventually_gt_atTop 1] with N pr tr si hn
  intro A hA hB hM hH hb Ω _ S
  subst N B M H
  obtain ⟨single,passes⟩ := pr A rfl rfl rfl rfl hb S
  have ha := passes si.count (dyadicScaleList A.n q.γ)
    (dyadicScale_mem_scaleRange hn q.hg.le)
  rw [← he] at ha single
  apply ha.mono
  intro ω hw R eq hx s trees arms
  subst q
  exact R.proposition_bulk ⟨s,tr,trees,arms,hg,si⟩ hx hc.le hd.le hw single hl


end
end NewtonI.Bulk
