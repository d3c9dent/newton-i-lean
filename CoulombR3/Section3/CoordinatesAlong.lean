import CoulombR3.Section3.CoordinatesCheck
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

def variation (w : Range) (Z : ℝ) (k b : ℕ) :=
  4 + Pins.variationCap Z (Pins.shifts w.g k b) + 200

def Along (w : Range) (B : ExtendedBackground) (ε D Z C₉ A : ℝ) (i n : ℕ) :=
  ∀ {P Q : GroupSystem n} (T : Twin P Q) (H : Full n),
    w.Prefixes B A P → w.Prefixes B A Q →
    let f := labels T.size T.l.one
    let h := labels T.size T.r.one
    w.Selected B A ε D Z H f → w.Selected B A ε D Z H h →
    Pins.actualF f w.ν = Pins.actualF h w.ν →
    Propagation H (duration P Q) (C₉*B.T) n ε (w.ν (i+1)) T.kE
      (Diagonal.eligible f h (w.ν (i+1)))

theorem along (B : ExtendedBackground) (e : w.Tiny ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ C₉ : ℝ, 1 ≤ C₉ →
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ i ≤ w.g, w.Along B ε D Z C₉ A i n := by
  have all := (Filter.eventually_all_finite (Set.finite_Iic w.g)).mpr fun i _ =>
    proposition_3_3_diag B (w.q (i+1)) w.hk w.hd (w.hd'.trans w.hu)
      w.ha e.1 (by linarith [e.cap]) e.zeta w.hβ w.hβγ w.hγ w.hC w.hc w.ar
  filter_upwards [all] with Z h
  intro D dp C₉ cp
  have a (i : ℕ) (hi : i ∈ Iic w.g) :
      ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, w.Along B ε D Z C₉ A i n := by
    obtain ⟨u,up,q⟩ := h i hi D dp C₉ cp
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds up)] with A ap au
    filter_upwards [q A ap (le_of_lt au)] with n o
    intro P Q T H p r f g sl sr same
    have rr : Exterior.Selected w.K w.g w.R w.δ w.α ε w.ζ D Z n (Pins.actualF f w.ν)
        H (total B A g) (stamps B A g) := by rw [same]; exact sr
    exact o T.size P Q (p _ (Nat.succ_le_succ hi)) (r _ (Nat.succ_le_succ hi)) _ H sl rr
  filter_upwards [(Filter.eventually_all_finite (Set.finite_Iic w.g)).mpr a] with A aa
  exact (Filter.eventually_all_finite (Set.finite_Iic w.g)).mpr aa

def LocalOK (w : Range) (B : ExtendedBackground) (ε D Z A : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (H : Full n),
    w.Prefixes B A P → ∀ {U : Pins.Calibration} {d M : ℝ}, Lane P B U (w.q 0) A d M →
    let f := labels hn hc
    w.Selected B A ε D Z H f →
    Complete H (Pins.actualF f w.ν) ∧ Sparse H A ε w.α hn hc

theorem local_ok (B : ExtendedBackground) (e : w.Tiny ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ A : ℝ, 0 < A →
    ∀ᶠ n : ℕ in atTop, w.LocalOK B ε D Z A n := by
  filter_upwards [complete w.hk w.hd (w.hd'.trans w.hu) w.ha e.1 e.zeta e.cap w.ar,
    sparse w.hk w.hd (w.hd'.trans w.hu) w.ha e.1 e.zeta w.ar] with Z h q
  intro D dp A ap
  filter_upwards [h D dp,q D dp] with n c s
  intro P hn hc H p U d M L f sel
  exact ⟨c hn (p 0 (Nat.zero_le _)) L rfl H sel,
    s hn P B w.p _ _ _ _ _ p.first ap _ H sel⟩

end Range

end
end CoulombR3.Section3.Coordinates
