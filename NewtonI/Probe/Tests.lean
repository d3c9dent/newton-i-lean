import NewtonI.Probe.Fixed
import NewtonI.Probe.Extension
import NewtonI.Probe.Events

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Probe
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3600


variable {B : NewtonBackground} {N K : ℕ} {R C c D : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {S : NewtonSample B N Ω}
def Path.member (P : Path B R) (N K : ℕ) :=
  0 ≤ P.s ∧ ∃ (k : ℕ) (TG : Net.TestGroup k) (i : Fin k),
    IsPullMember B N K R P.s TG i ∧ TG.x i = P.X ∧ TG.v i = P.V

def risk (N : ℕ) (R C c : ℝ) := C * Real.exp (-c*N*R^2*probeH N / probeLog N)
def Tests (S : NewtonSample B N Ω) (K : ℕ) (C c D : ℝ) :=
  ∀ {R : ℝ} (P : Path B R), Scaled B N R → P.member N K →
    (∀ ω, P.single S ω D) ∧ ∀ G, IsTestInterval P.s (2*probeH N) G →
        High S.P (risk N R C c) (fun ω => P.grid S ω C G)

universe u
theorem fixed (B : NewtonBackground) (K : ℕ) :
    ∃ C c D : ℝ, 0 < C ∧ 0 < c ∧ 0 < D ∧ ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (S : NewtonSample B N Ω), Tests S K C c D := by
  obtain ⟨C,hC,c,hc,N₀,h⟩ := pull_probeConcentration B K
  obtain ⟨D,hD,p⟩ := probeSingleBounds_of_isProbeMember B K
  refine ⟨C,c,D,hC,hc,hD,N₀,?_⟩
  intro N hn Ω _ S R P x hp
  obtain ⟨hs,k,TG,i,hi,hx,hv⟩ := hp
  constructor
  · intro ω
    unfold Path.single
    rw [← hx,← hv]
    exact p x.n S ω R P.s x.positive x.one hs P.length x.ok.2.2.1 TG i hi
  · rintro G ⟨a,b,ha,hab,hb,hlen,rfl⟩
    unfold Path.grid
    rw [← hx,← hv]
    have hy : 2*(R*(Real.log (N:ℝ))^2) ≤ Real.sqrt R := by
      have h' := x.ok.2.2.2.1
      unfold probeLog at h'
      linarith
    exact h N hn S R P.s x.positive x.ok.2.1 x.ok.2.2.1 hy hs P.length TG i hi
      a b ha hab hb hlen

def Checked (P : Path B R) (S : NewtonSample B N Ω) (C : ℝ) (ω : Ω) :=
  ∀ a b : Fin (slots N),
    IsTestInterval P.s (2*probeH N) (Icc (grid N a) (grid N b)) →
      P.grid S ω C (Icc (grid N a) (grid N b))

lemma Tests.check (h : Tests S K C c D) (hC : 0 ≤ C)
    (P : Path B R) (x : Scaled B N R) (m : P.member N K) :
    High S.P (slots N*(slots N*risk N R C c)) (Checked P S C) := by
  have := S.hP
  have hp := (h P x m).2
  let W (a b : Fin (slots N)) := Icc (grid N a) (grid N b)
  have h₁ : ∀ a b : Fin (slots N), High S.P (risk N R C c)
      (fun ω => IsTestInterval P.s (2*probeH N) (W a b) → P.grid S ω C (W a b)) := by
    intro a b
    by_cases he : IsTestInterval P.s (2*probeH N) (W a b)
    · exact (hp _ he).mono (fun _ hx _ => hx)
    exact High.sure (by unfold risk;positivity) (fun _ hi => (he hi).elim)
  have h₂ := High.each (fun a => High.each (h₁ a))
  simp only [Fintype.card_fin] at h₂
  exact h₂


end
end NewtonI.Probe
