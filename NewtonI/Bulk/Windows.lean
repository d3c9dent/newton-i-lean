import NewtonI.Bulk.Ratio

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Occupation Net
open scoped Classical
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D G r ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {S : NewtonSample A.D.B A.n Ω} {ω : Ω}

open Bulk
def Windows (C D : ℝ) :=
  ∀ i, ∀ t ∈ R.P.J, ∀ r, Probe.Listed A.n R.q.γ r → R.rho t ≤ r →
    (∃ z, r = dyadicScaleList A.n R.q.γ z) →
    pullWindows A.D.B (R.P.X i) (R.P.V i) R.refX R.refV r t C ∧
    probeSingleBounds (R.P.X i) (R.P.V i) R.refX R.refV r t D

lemma windows (a : R.Control G) (hx : ∀ i, R.P.x i = S.Z i ω)
    (hp : ∀ z, Probe.Passes S R.q R.q.K (dyadicScaleList A.n R.q.γ z) C ω)
    (hs : ∀ r, Probe.Listed A.n R.q.γ r → Probe.Singles S R.q R.q.K r D) :
    R.Windows C D := by
  rintro i t ht r hr hρ ⟨z,rfl⟩
  let X := R.full (R.block R.q.β i)
  have sub := R.block_size a.tree R.q.bp i
  obtain ⟨j,hj⟩ := ordered_surj (self_mem_bulkStrongComponent (R.strong R.q.β) i)
  have he : X.label j = i := hj
  have hX := R.component_probe a i ht hρ
  have hw := hp z sub X t hX j
  have ha := hs _ hr sub X t hX j ω
  rw [Selection.X,Selection.V,he] at hw ha
  have ey : R.refX = (fun j t => S.Y j t ω) := by
    funext j t; rw [refX,hx]; rfl
  have ev : R.refV = (fun j t => S.U j t ω) := by
    funext j t; rw [refV,hx]; rfl
  rw [ey,ev]
  exact ⟨hw,ha⟩

abbrev hits (i : Fin A.n) (r : ℝ) (J : Set ℝ) :=
  probeHits (R.P.X i) (R.P.V i) R.refX R.refV r J
abbrev sampleA (i j : Fin A.n) (r : ℝ) (J : Set ℝ) (ν : ℕ) :=
  probeSingularIntegral (R.P.X i) (R.P.V i) (R.refX j) (R.refV j) r J ν
abbrev sampleF (i j : Fin A.n) (r : ℝ) (J : Set ℝ) :=
  pullIntegral (R.P.X i) (R.P.V i) (R.refX j) (R.refV j) r J
abbrev testPair (i j : Fin A.n) (hr : 0 < r) : Probe.Trace r :=
  ⟨R.P.X i,R.P.V i,R.refX j,R.refV j,R.P.s,hr,
    R.P.cX i,R.P.cV i,R.c_refX j,R.c_refV j⟩

structure Slice (G C D : ℝ) (i : Fin A.n) (u t r : ℝ) : Prop where
  ctrl : R.Control G
  c : 0 ≤ C
  d : 0 ≤ D
  time : t ∈ R.P.J
  left : u ∈ Icc 0 t
  short : t-u ≤ R.step
  listed : Probe.Listed A.n R.q.γ r
  lower : R.rho t ≤ r
  upper : r ≤ 2*R.rho t
  count : ((R.hits i r (Icc u t)).card:ℝ) ≤ C * R.N * r ^ 2 * R.step
  second : R.N⁻¹ * (∑ j, R.sampleA i j r (Icc u t) 2) ≤ C * R.step
  third : R.N⁻¹ * (∑ j, R.sampleA i j r (Icc u t) 3) ≤ C * R.logN * R.step
  signed : ‖R.N⁻¹ • (∑ j, R.sampleF i j r (Icc u t))
        - ∫ v in Icc u t, R.P.E i v‖ ≤ C * r * R.logN * R.step
  single : probeSingleBounds (R.P.X i) (R.P.V i) R.refX R.refV r t D

lemma slice (a : R.Control G) (hc : 0 ≤ C) (hd : 0 ≤ D) (h : R.Windows C D)
    (i : Fin A.n) (ht : t ∈ R.P.J) (hu : u ∈ Icc 0 t) (hs : t-u ≤ R.step) :
    ∃ r, R.Slice G C D i u t r := by
  obtain ⟨z,hz,hy⟩ := exists_dyadicScale_between R.thre R.q.hg ht.1 (R.time_one ht) a.size.scale
  let r := dyadicScaleList A.n R.q.γ z
  have hr : Probe.Listed A.n R.q.γ r := dyadicScale_mem_scaleRange R.two R.q.hg.le z
  obtain ⟨hw,hd'⟩ := h i t ht r hr hz ⟨z,rfl⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw u t hu.1 hu.2 le_rfl hs _ Ioo_subset_Icc_self Subset.rfl
  exact ⟨r,a,hc,hd,ht,hu,hs,hr,hz,hy,h₁,h₂,h₃,h₄,hd'⟩


end
end NewtonI.Physical.Trial
