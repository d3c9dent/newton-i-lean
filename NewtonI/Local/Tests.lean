import NewtonI.Weights.Shell

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Local
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Weights
open scoped Classical

/-! Edge data and the five tests of Newton-I. The classification below
uses the actual enhanced measure, not a shellwise bound on the raw weight. -/
structure Edges (ι : Type*) where
  n : ℕ
  sample : 3 ≤ (n:ℝ)
  path : ι → Pulse
  same : ∀ e, (path e).n = n
  extra : ∀ e, Extra (path e)
  τ : ι → ℝ
  nearest : ∀ e, τ e ∈ (path e).J
  minimal : ∀ e, ∀ t ∈ (path e).J, (path e).r (τ e) ≤ (path e).r t
  neighbors : ι → Finset ι

namespace Edges
variable {ι : Type*} (G : Edges ι)

abbrev N := (G.n:ℝ)
abbrev S := Pair.scale G.n
abbrev adj (e f : ι) := f ∈ G.neighbors e
abbrev μ (e : ι) := (G.extra e).ω.μ
abbrev w (e : ι) := (G.extra e).w
abbrev Q (e : ι) := (G.path e).Q
abbrev p (e : ι) := (G.path e).r (G.τ e)
def θ (e : ι) := (G.N * G.p e * G.Q e^2)⁻¹
def h (e : ι) := G.p e / G.Q e
def A (e : ι) := (G.N * G.p e^2 * G.Q e^2)⁻¹
abbrev star (e : ι) := (G.path e).dStar.mass
abbrev wQ (e : ι) (j : ℕ) := (G.extra e).mass j
abbrev DQ (e : ι) (j : ℕ) := Extra.dmass (G.path e) j
def D (e : ι) (J : Set ℝ) := ∫ t in J ∩ (G.path e).J, (G.path e).D t
def totalD (e : ι) (J : Set ℝ) := ∑ f ∈ G.neighbors e, G.D f J
def Δ := G.N^(-(3/100:ℝ))
def R (e : ι) := PrefixMass.spread (G.μ e) (G.path e).a (G.path e).T G.Δ (G.path e).s

lemma N_one : 1 < G.N := by linarith [G.sample]
lemma nn : 0 < G.N := zero_lt_one.trans G.N_one
lemma QQ (e : ι) : 0 < G.Q e := (G.path e).QQ
lemma pp (e : ι) : 0 < G.p e := (G.path e).rad _ (G.nearest e)
lemma ww (e : ι) : 0 < G.w e := (G.extra e).w_pos
lemma θ_pos (e : ι) : 0 < G.θ e :=
  inv_pos.mpr (mul_pos (mul_pos G.nn (G.pp e)) (pow_pos (G.QQ e) 2))
lemma hh (e : ι) : 0 < G.h e := div_pos (G.pp e) (G.QQ e)
lemma Q_lower (e : ι) : G.N^(-(1/3:ℝ)) ≤ G.Q e := by
  have h := (G.path e).scale_lower _ (G.path e).zero
  rw [G.same,Pair.scale,neg_div] at h
  exact h
lemma width (e : ι) : G.h e = (G.N * G.Q e^3 * G.θ e)⁻¹ := by
  have hp := G.pp e
  have hq := G.QQ e
  have hn := G.nn
  unfold h θ
  field_simp
lemma height (e : ι) : G.A e = G.N * G.Q e^2 * G.θ e^2 := by
  have hp := G.pp e
  have hq := G.QQ e
  have hn := G.nn
  unfold A θ
  field_simp

lemma tail_attained (e : ι) :
    ∃ z ∈ Icc (-(G.path e).a) (G.path e).T,
      G.R e = (G.μ e).real {t | G.Δ < |t-z|} := by
  let := (G.extra e).ω.finite
  let := (G.extra e).ω.nonatomic
  obtain ⟨z,hz,he⟩ := PrefixMass.attained (G.μ e)
    (show 0 ≤ G.Δ from Real.rpow_nonneg G.nn.le _)
    (show -(G.path e).a ≤ (G.path e).T by linarith [(G.path e).time,(G.path e).back]) (G.path e).s
  exact ⟨z,hz,he.trans (PrefixMass.at_end ((G.extra e).ω.end_time (G.path e).origin) _)⟩

variable (P : LocalTestParams)

def isolated (e : ι) := ∃ j, 0 < G.wQ e j ∧
  ∀ f, G.adj e f → G.w f ≤ G.N^(1-P.rho)*dyad j^2

def recent (e : ι) := G.w e ≤ G.N^(4*P.sigma) ∧ G.R e ≤ G.N^(-(1/1000:ℝ))
def fuse (e : ι) := G.Q e ≤ G.N^(-(1/3:ℝ)+P.nu)
def angle (e : ι) := G.isolated P e ∧ G.N^(-P.chi) ≤ G.θ e
def H := G.N^(-P.nu)
def testLevel (e : ι) := G.N^(1-4*P.chi) * G.Q e^2

structure Tests : Prop where
  tree : ∀ e f, G.adj e f → G.w e * G.w f ≤ G.N^(1+P.deltaStar)
  weight : ∀ e f j, G.adj e f → G.N^P.lam < G.wQ e j →
    G.w f ≤ G.N^(1-P.rho)*dyad j^2
  slow : ∀ e f j, G.adj e f → dyad j ≤ G.N^(-P.sigma) → G.N^(-P.a) < G.DQ e j →
    G.w f ≤ G.N^(1-P.rho)*dyad j^2
  spread : ∀ e f, G.adj e f → G.N^(1-3*P.sigma) < G.w f → G.N^(-P.a/2) < G.star e →
    G.R e ≤ G.N^(-(1/1000:ℝ))
  deflection : ∀ e f, G.adj e f → G.N^(1-P.rhoStar)*G.Q e^2 < G.w e →
    G.w f ≤ G.N^P.lamStar
  interval : ∀ e a b, -(G.path e).a ≤ a → a ≤ b → b ≤ (G.path e).T →
    b-a ≤ G.H P → G.N^(-(1/3:ℝ)+P.nu) ≤ G.Q e →
    G.testLevel P e < (G.μ e).real (Icc a b) →
    G.totalD e (Icc a b) ≤ G.N^(-10*P.chi)

end Edges

end
end NewtonI.Local
