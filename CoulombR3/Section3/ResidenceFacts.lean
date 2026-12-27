import CoulombR3.Section3.ResidenceBulk
open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.TwoChords
open Section1 Section2 SimpleGraph Section2.Sync TreeVolume
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {B : ExtendedBackground} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
open Section2.Particles Diagonal Orbit TreeVolume.Kick FirstEquality Specification
open PinMoment

variable {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {i j z : Fin n} {P : GroupSystem n} {U : Pins.Calibration}
    {r : Coordinates.Range} {e : LocalEdge P}
    {s t t' p q Q H W a b A d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3}

namespace Residence

open Spread
variable {bM κ : ℝ} {f g : LocalEdge P}

def rawC (B : ExtendedBackground) (r : Coordinates.Range) :=
  (localPair_profile_bounds.{0} B.toVlasovBackground r.β).choose

lemma rawC_one (B : ExtendedBackground) (r : Coordinates.Range) : 1 ≤ rawC B r :=
  (localPair_profile_bounds.{0} B.toVlasovBackground r.β).choose_spec.choose_spec.1

structure Facts (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (P : GroupSystem n) : Prop where
  pr : r.Prefixes B A P
  hn : 3 ≤ P.N
  shell : Shell P (shellC B.toVlasovBackground r.β)
  trace : Trace B.toVlasovBackground r.β A P
  lower : ∀ i j, i ≠ j → ∀ t ∈ Icc 0 P.t₁, P.N^(-(1/3:ℝ)) ≤ P.qScale i j t
  raw : ∀ i j, i ≠ j → ∀ t ∈ Icc 0 P.t₁,
    P.r i j t + ‖P.vRel i j t‖ + (Real.sqrt (P.N*P.r i j t))⁻¹ ≤ rawC B r
  fits : ∀ e : LocalEdge P, e.IsolatedAtSpeed B.toVlasovBackground U.ε →
    ∃ F, U.peak B e = some F
  ap : 0 < A

lemma facts (cl : r.Clocks B U bM) (ap : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ P : GroupSystem n, r.Prefixes B A P → Facts r B U A P := by
  obtain ⟨C,_,cp,_,n₀,ok⟩ := proposition_bulk_proof B.toVlasovBackground r.β r.γ
    r.hβ r.hβγ r.hγ r.C r.hC A ap r.c r.hc
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 3] with n hn n3 P x
  obtain ⟨_,_,S,sample,s,sys,state,sep,probe,tr,arm,_⟩ := x.first
  obtain ⟨co,groups,rem,_⟩ := ok n hn S sample s P sys state sep probe tr arm
  obtain ⟨oc,tc⟩ := measured sys n3 ap groups
  have u := (localPair_profile_bounds.{0} B.toVlasovBackground r.β).choose_spec.choose_spec.2.2.2 sys groups
  refine ⟨x,by rw [(physical x.first).size];exact_mod_cast n3,oc,tc,
    fun _ _ h _ t => (localPair_trace_of_bulk sys n3 ap groups h t).1,
    fun i j h => (u i j h).1,?_,ap⟩
  intro e he
  have v := cl.avail sys groups e he
  unfold Pins.Calibration.peak
  rw [dif_pos ⟨he,v⟩]
  exact ⟨_,rfl⟩

variable (h : Facts r B U A P)
include h
lemma Facts.start : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,(physical h.pr.first).nn⟩
lemma Facts.sep (e : LocalEdge P) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    0 < P.r e.left e.right t :=
  P.hsep e.left e.right e.property.2.1 e.property.2.2 t
    (by simpa only [(prefix_info h.pr.first).2.1] using ht)

lemma Facts.initial (e : LocalEdge P) :
    (P.N * P.r e.left e.right 0 ^ 2 * e.initialScale^2)⁻¹ ≤
      A*Real.log P.N*Section3.weight B A e := by
  have x := prefix_info h.pr.first
  rw [Section3.weight,P.pulseWeight_total_formula e.left e.right x.2.1 e.property.2 (h.sep e) B.hT h.hn x.2.2.2,
    ←mul_assoc,mul_inv_cancel₀ (mul_pos h.ap (log_pos_of_three_le h.hn)).ne',one_mul]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr (blockLen_pos B.hT h.hn).le) (P.I_int_nonneg _ _ _)))
    (P.W_int_nonneg (h.sep e) measurableSet_Icc le_rfl)

lemma Facts.raw_le (ij : i ≠ j) (ht : t ∈ Icc 0 P.t₁) :
    P.r i j t + ‖P.vRel i j t‖ ≤ rawC B r * P.qScale i j t := by
  have hh := h.raw _ _ ij t ht
  have c := rawC_one B r
  unfold GroupSystem.qScale
  have x := inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r i j t))
  rcases min_choice (1:ℝ) (P.r i j t + ‖P.vRel i j t‖ + (Real.sqrt (P.N*P.r i j t))⁻¹) with z|z
  · rw [z,mul_one]; linarith
  rw [z]
  exact (le_add_of_nonneg_right x).trans
    (le_mul_of_one_le_left (by unfold GroupSystem.r; positivity) c)

end Residence

end
end CoulombR3.Section3.TwoChords
