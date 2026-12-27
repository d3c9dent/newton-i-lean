import NewtonI.Sync.Shorten
import NewtonI.Sync.Moving
import NewtonI.Sync.Restriction

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

open PrefixMass
variable {S : Set ℝ}

def correction (e : Edge A.n) (t : ℝ) :=
  ((R.earlier t).G.extra e).Λ - (R.G.extra e).Λ
lemma c_correction (e : Edge A.n) : Continuous (R.correction e) :=
  (R.c_factor e).sub continuous_const

/-- Reweight the raw part on the whole prefix. A fixed truncation of
the final measure would miss the second term. -/
lemma reweight (e : Edge A.n) (t : ℝ) (hm : MeasurableSet S) :
    ((R.earlier t).G.μ e).real S =
      PrefixMass.mass (R.G.μ e) S (R.liveTime t) + R.correction e t *
      PrefixMass.mass (R.G.path e).raw.μ S (R.liveTime t) := by
  let F := R.G.extra e
  let G := (R.earlier t).G.extra e
  apply shorter F.ω (R.G.path e).raw G.ω (R.liveTime_mem t) (R.G.path e).dd _ _ hm
  · change G.Λ*(R.G.path e).raw.init =
      F.Λ*(R.G.path e).raw.init + (G.Λ-F.Λ)*(R.G.path e).raw.init
    ring
  · intro v _
    let Y := R.G.path e
    change G.Λ*Y.raw.f v+G.B v*Y.D v/Y.Z =
      F.Λ*Y.raw.f v+F.B v*Y.D v/Y.Z + (G.Λ-F.Λ)*Y.raw.f v
    rw [show G.B=F.B from R.unchanged t e]
    ring

lemma c_omega (e : Edge A.n) (hm : MeasurableSet S) :
    Continuous (fun t => ((R.earlier t).G.μ e).real S) := by
  simp_rw [fun t => R.reweight e t hm]
  exact ((cont_mass (R.G.extra e).ω S).comp R.c_live).add
    ((R.c_correction e).mul ((cont_mass (R.G.path e).raw S).comp R.c_live))

lemma c_dStar (e : Edge A.n) (hm : MeasurableSet S) :
    Continuous (fun t => ((R.earlier t).G.path e).dStar.μ.real S) := by
  have h (t : ℝ) := truncation (R.G.path e).dStar ((R.earlier t).G.path e).dStar
    (R.liveTime_mem t) (R.G.path e).dd rfl rfl hm
  convert (cont_mass (R.G.path e).dStar S).comp R.c_live using 1
  exact funext h

lemma c_weight (e : Edge A.n) : Continuous (fun t => (R.earlier t).G.w e) :=
  R.c_omega e MeasurableSet.univ

lemma c_quantile (e : Edge A.n) (p : ℝ) : Continuous (fun t => (R.earlier t).quant e p) :=
  moving (a:=fun _ => -(R.G.path e).d) (b:=R.liveTime)
    (μ:=fun t => (R.earlier t).G.μ e) continuous_const R.c_live
    (fun t => ((R.earlier t).G.extra e).law)
    (fun _ => R.c_omega _ measurableSet_Iic) (R.c_weight e) p

theorem first_safe (hp : 0 < R.P.s)
    (h : ∀ t ∈ Ico 0 R.P.s, ¬ Sync.Test (· ≤ ·) ⊤ (R.earlier t).eventQ (R.earlier t).eventW k
      (R.N^(-a)) (R.N^b) (R.N^(-2*a))) : R.cycleSafe k a b := by
  have he := Sync.first_safe (q:=fun t => (R.earlier t).eventQ) (w:=fun t => (R.earlier t).eventW)
    (fun l p => R.c_quantile (R.label l) p) (fun l => R.c_weight (R.label l)) hp h
  rw [R.earlier_end] at he
  exact he

end
end NewtonI.Physical.Trial
