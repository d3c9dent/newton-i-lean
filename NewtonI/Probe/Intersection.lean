import NewtonI.Probe.Classes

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

def probCost (N K : ℕ) (q : Settings) (R W C c : ℝ) :=
  ((K:ℝ)+1)*(slots N*(base N K q W*(K*(slots N*(slots N*risk N R C c)))))

def CoveredAt {K : ℕ} (S : NewtonSample A.D.B A.n Ω) (q : Settings) (R C : ℝ)
    (k : ℕ) (u : ℝ) (ω : Ω) :=
  ∀ (X : Selection A k), Class q R u X → ∀ i,
    ∃ P : Path A.D.B R, P.s = u ∧
      (∀ t ∈ P.dom, ‖X.X i t-P.X t‖ ≤ R/10 ∧ ‖X.V i t-P.V t‖ ≤ Real.sqrt R/8) ∧
      P.member A.n K ∧ Checked P S C ω

namespace Ready
variable (r : Ready A q K R W)
include r
lemma check_prefix (hc : 0 ≤ C) (h : Tests S K C c D)
    (hk : k ≤ K) (u : ℝ) :
    High S.P (base A.n K q W*(K*(slots A.n*(slots A.n*risk A.n R C c))))
      (CoveredAt (K:=K) S q R C k u) := by
  have := S.hP
  have h₀ : 0 ≤ slots A.n*(slots A.n*risk A.n R C c) := by unfold risk; positivity
  by_cases hu : u ∈ A.I
  swap
  · apply High.sure (by unfold base; positivity)
    exact fun _ X x => (hu (X.P.full (Class.time x))).elim
  obtain ⟨T,hT,mem,hit⟩ := r.cover hk hu
  have hs : ∀ X ∈ T, High S.P (k*(slots A.n*(slots A.n*risk A.n R C c)))
      (fun ω => ∀ (hx : Class q R u X), ∀ i,
        Checked (path X hx.time r.scaled.positive i) S C ω) := by
    intro X hX
    have hx := mem X hX
    have h₁ := High.each (fun i => h.check hc (path X hx.time r.scaled.positive i)
      r.scaled (r.accepted hk hx i))
    rw [Fintype.card_fin] at h₁
    exact h₁.mono (fun _ p _ => p)
  apply (High.finite T hs).relax (mul_le_mul hT
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) h₀)
    (mul_nonneg (by positivity) h₀) (by unfold base; positivity)) |>.mono
  intro ω hg X hx i
  obtain ⟨Y,hy,hxy⟩ := hit X hx
  exact ⟨path Y (mem Y hy).time r.scaled.positive i,rfl,
    fun _ ht => ⟨hxy.1 i _ ht,hxy.2 i _ ht⟩,r.accepted hk (mem Y hy) i,hg Y hy (mem Y hy) i⟩

lemma check_grid (hc : 0 ≤ C) (h : Tests S K C c D) :
    High S.P (probCost A.n K q R W C c) (fun ω =>
      ∀ k ≤ K, ∀ j : Fin (slots A.n),
        CoveredAt (K:=K) S q R C k (grid A.n j) ω) := by
  have := S.hP
  have hh := High.each (fun k : Fin (K+1) => High.each (fun j : Fin (slots A.n) =>
    r.check_prefix hc h (Nat.le_of_lt_succ k.isLt) (grid A.n j)))
  simp only [probCost,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hh ⊢
  exact hh.mono (fun _ p k hk => p ⟨k,Nat.lt_succ_of_le hk⟩)
end Ready


end
end NewtonI.Probe
