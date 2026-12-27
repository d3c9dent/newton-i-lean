import CoulombR3.Section3.RestoreAbsorb
import CoulombR3.Section3.RestoreCombined
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks
open Coordinates.Range
variable {c : Scene H} {η : ℝ} {e : w.Tiny ε} {x y z : H.verts} {j₁ : Sym2 H.verts}
  {s₀ u₀ : ℝ}

def Feasible (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M Z D C : ℝ) (k b n i : ℕ) :=
  easy w B Z D (w.ν (i+1)) k b n ∧ ∀ η Y : ℝ, 100*w.ν (i+1) < η → 0 ≤ Y →
    combined w B (w.q i) (C₀ U M) C D η (w.ν (i+1)) Y n ≤ aim η (w.ν (i+1)) Y n

structure Standard (w : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M ε d Z D A η C : ℝ) (k b n : ℕ) : Prop where
  cp : 0 ≤ C
  tiny : w.Tiny ε
  large : top w ≤ η
  dp : 0 < D
  ap : 0 < A
  mp : 1 ≤ M
  γsmall : w.γ < η
  edge : Boundary w B A D Z ε n
  ready : ∀ P : GroupSystem n, w.Prefixes B A P → Ready w B A η P
  moments : ∀ i ≤ w.g, w.Moments B U M d A k n i
  window : w.Window B U M A d k n
  all : Uniform w B A C n
  fee : ∀ i ≤ w.g, Feasible w B U M Z D C k b n i

lemma standards (B : ExtendedBackground) (u : w.Clocks B U M) (e : w.Tiny ε)
    (slots : Pins.Slots w.g w.ν d) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ A : ℝ, 0 < A → ∀ k b : ℕ,
    ∀ η : ℝ, top w ≤ η → w.γ < η →
    ∀ᶠ n : ℕ in atTop, ∃ C, Standard w B U M ε d Z D A η C k b n := by
  filter_upwards [boundary B e] with Z bd
  intro D dp A ap k b η l s
  obtain ⟨C,all,cp⟩ := ((uniform w B ap).and (eventually_ge_atTop 0)).exists
  have v (i) (hi : i ∈ Iic w.g) :
      ∀ᶠ n : ℕ in atTop, Feasible w B U M Z D C k b n i := by
    have a : 0 < w.ν (i+1) := (w.q (i+1)).hnu_pos
    obtain ⟨r,t,o⟩ := slack e hi w.active
    have p : 10*w.ν (i+1) ≤ (w.q i).nu := by
      unfold LocalTestParams.chi at o
      linarith only [r,t,o,a,e.1]
    exact (easy_event w B Z k b dp a).and (shrink w B (w.q i) (C₀_nn U u.one) cp dp a p)
  filter_upwards [bd D dp A ap,ready w B ap s,moments e u slots ap k,Range.window u ap slots k,
    all,(eventually_all_finite (Set.finite_Iic w.g)).mpr v] with n t r m q a f
  exact ⟨C,cp,e,l,dp,ap,u.one,s,t,r,m,q,a,f⟩

lemma Standard.data (s : Standard w B U M ε d Z D A η C k b n)
    (h : Duo w B U M ε d Z D A k b c T) : Basic w B U M ε d Z D A η k b c T :=
  ⟨h,s.tiny,s.large,s.dp,s.ap,s.mp,s.γsmall,s.edge,s.window.lane P h.l.phys _ h.l.valid,
    s.ready P h.l.phys,s.ready Q h.r.phys,s.moments _ h.l.valid T.size T.l.one T.r.one H c.t
      c.req.sync h.l.phys h.r.phys h.l.allowed h.r.allowed⟩

end
end CoulombR3.Section3.Restoration
