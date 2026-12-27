import CoulombR3.Section3.PinsTail
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 2300000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



/-- One choice of isolation threshold, comparison constants and minimizing profiles
for every listed value of ν. These choices precede the graph and the stamps. -/
structure Calibration where
  ε : ℝ
  c : ℝ
  C : ℝ
  Cq : ℝ
  Θ : ℝ
  R : ℝ
  he : 0 < ε
  hc : 0 < c
  hC : 0 < C
  hq : 1 ≤ Cq
  ht : 0 < Θ
  hr : 1 ≤ R

/-- Least minimizer on a compact real interval, including singleton intervals. -/
def firstMin (a b : ℝ) (f : ℝ → ℝ) :=
  sInf {x ∈ Icc a b | ∀ y ∈ Icc a b, f x ≤ f y}

lemma firstMin_spec {a b : ℝ} {f : ℝ → ℝ} (le : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    IsLeast {x ∈ Icc a b | ∀ y ∈ Icc a b, f x ≤ f y} (firstMin a b f) := by
  obtain ⟨x,m,t⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr le) h
  have e : {x ∈ Icc a b | ∀ y ∈ Icc a b, f x ≤ f y} =
      {y ∈ Icc a b | f y ≤ f x} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2 x m⟩,fun h => ⟨h.1,fun _ b => h.2.trans (t b)⟩⟩
  unfold firstMin
  rw [e]
  exact (isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le h continuousOn_const) (fun _ h => h.1)).isLeast_sInf ⟨x,m,le_rfl⟩

def earliest (e : LocalEdge P) := firstMin 0 P.t₁ (P.r e.left e.right)

namespace Calibration
variable (u : Calibration)

def fits (e : LocalEdge P) (F : PulseProfile P e.left e.right) : Prop :=
  F.Q = e.initialScale ∧ F.c = u.c ∧ F.C = u.C ∧ F.Cq = u.Cq ∧
  pulseTheta P.N F.p F.Q ≤ u.Θ ∧ F.p ≤ u.R ∧
  (∀ t ∈ Icc 0 P.t₁, F.p ≤ P.r e.left e.right t)

def available (B : ExtendedBackground) (β : ℝ) : Prop :=
  ∀ {N : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {S : CharacteristicSample B.toVlasovBackground N Ω} {ω : Ω} {s : ℝ}
    {P : GroupSystem N}, IsPhysicalSystem B.toVlasovBackground S ω s P →
    ∀ {G : SimpleGraph (Fin N)},
    (∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B.toVlasovBackground P s (bulkKStar β) U) →
    ∀ e : LocalEdge P, e.IsolatedAtSpeed B.toVlasovBackground u.ε →
      ∃ F, u.fits e F ∧ F.tau = earliest e

theorem exists_available (B : ExtendedBackground) (β : ℝ) :
    ∃ u : Calibration, u.available B β := by
  obtain ⟨ε,c,C,Cq,Θ,he,hc,hC,hq,ht,pf⟩ := pulse_minimum_profile B β
  obtain ⟨R,_,hr,_,_,bounds⟩ := localPair_profile_bounds B.toVlasovBackground β
  refine ⟨⟨ε,c,C,Cq,Θ,R,he,hc,hC,hq,ht,hr⟩,?_⟩
  intro N Ω _ S ω s P sys G bulk e iso
  have z : 0 ≤ P.t₁ := sys.2.2.1 ▸ P.ht
  have cont : ContinuousOn (P.r e.left e.right) (Icc 0 P.t₁) :=
    (((P.hx_cont e.left).sub (P.hx_cont e.right)).norm).mono (by rw [sys.2.2.1])
  let τ := earliest e
  have htau : τ ∈ Icc 0 P.t₁ := (firstMin_spec z cont).1.1
  have hmin := (firstMin_spec z cont).1.2
  obtain ⟨F,eq,Q,c₀,C₀,q,theta⟩ := pf sys bulk e iso τ htau hmin
  refine ⟨F,⟨Q,c₀,C₀,q,theta,?_,?_⟩,eq⟩
  case refine_2 =>
    change ∀ t ∈ Icc 0 P.t₁, P.r e.left e.right F.tau ≤ _
    rw [eq]; exact hmin
  have hh := (bounds sys bulk e.left e.right e.property.2.2).1 F.tau F.htau
  change P.r e.left e.right F.tau ≤ R
  linarith only [hh, norm_nonneg (P.vRel e.left e.right F.tau),
    inv_nonneg.mpr (Real.sqrt_nonneg (P.N * P.r e.left e.right F.tau))]

def peak (B : ExtendedBackground) (e : LocalEdge P) : Option (PulseProfile P e.left e.right) :=
  if he : e.IsolatedAtSpeed B.toVlasovBackground u.ε ∧ ∃ F, u.fits e F ∧ F.tau = earliest e then some he.2.choose
  else none

theorem peak_fits {B : ExtendedBackground} {e : LocalEdge P}
    {F : PulseProfile P e.left e.right} (h : u.peak B e = some F) :
    u.fits e F := by
  unfold peak at h
  split at h
  · rename_i a
    rw [← Option.some.inj h]
    exact a.2.choose_spec.1
  simp at h

lemma peak_first {B : ExtendedBackground} {e : LocalEdge P}
    {F : PulseProfile P e.left e.right} (h : u.peak B e = some F) :
    F.tau = earliest e := by
  unfold peak at h
  split at h
  · rename_i a
    rw [← Option.some.inj h]
    exact a.2.choose_spec.2
  simp at h

def radiusAt (B : ExtendedBackground) (e : LocalEdge P) :=
  (u.peak B e).elim 0 (fun F => F.p)
def centre (B : ExtendedBackground) (e : LocalEdge P) :=
  (u.peak B e).elim 0 (fun F => F.tau)
def width (B : ExtendedBackground) (e : LocalEdge P) :=
  (u.peak B e).elim 0 (fun F => F.h)
def angle (B : ExtendedBackground) (e : LocalEdge P) :=
  pulseTheta P.N (u.radiusAt B e) e.initialScale

end Calibration


end
end CoulombR3.Section3.Pins
