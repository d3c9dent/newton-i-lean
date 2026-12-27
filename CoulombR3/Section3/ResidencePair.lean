import CoulombR3.Section3.ResidenceTight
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

variable {F : PulseProfile P e.left e.right}

open Anchor
variable (ok : Room r B U A μ n) (h : Facts r B U A P)

open VelocityTest Reduction
variable {b₀ η : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I D : Full n}
    {S : Set (Fin n)} {o : Option (LocalEdge P)}

variable {D₀ : ℝ}

variable (buf : Buffer U K μ n) (light : ordinary B A μ e)
    (iso : Isolated U B e)

variable (hx : near B P i X E) (hy : near B P j Y E)
    (cx : Moves B X) (cy : Moves B Y) (ep : E ≤ P.N^(-(1/3:ℝ)))

variable (size : Sized r B U K C)

lemma distinct (w : name e = s(i,j)) : i ≠ j := by
  rcases same_at w with ⟨a,b⟩|⟨a,b⟩
  · rw [←a,←b];exact e.property.2.2
  rw [←a,←b]; exact Ne.symm e.property.2.2

include h size cx cy hx hy ep

lemma crude (neq : i ≠ j) (eq : equivalent P i j) (hb : 0 < b) (s₀ : s ≤ P.t₁) :
    Speed B P X Y C 1 ∧ Tight B X Y s E b (C*P.N^(1/3:ℝ)) := by
  have pn := P.hN
  constructor
  · intro t ht
    rw [mul_one]
    refine (near_bound h hx hy neq ht).trans (le_trans ?_ size.crude)
    have z := ep.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [h.hn]) (by norm_num))
    exact add_le_add (mul_le_of_le_one_right (by linarith [rawC_one B r]) (min_le_left ..))
      (mul_le_of_le_one_right (by norm_num) z)
  exact kernel_cost h hx hy cx cy neq eq (Real.rpow_pos_of_pos pn _) (h.lower _ _ neq)
    hb s₀ (by rw [Real.rpow_neg pn.le,mul_assoc,mul_inv_cancel₀
      (Real.rpow_pos_of_pos pn _).ne',mul_one]; exact size.direct)

include iso
lemma finer (w : name e = s(i,j)) (al : Aligned U K e q)
    (eq : equivalent P i j) (hb : 0 < b) (s₀ : s ≤ P.t₁) :
    Speed B P X Y C q ∧ Tight B X Y s E b (C/q) := by
  have pn := P.hN
  have qp := al.qp
  have cp := zero_lt_one.trans_le U.hq
  have kp := zero_lt_one.trans_le size.one
  have gp : 0 < Gain U K := by unfold Gain; positivity
  have rp := zero_lt_one.trans_le (rawC_one B r)
  obtain ⟨F,a⟩ := h.fits e iso
  have lower := h.lower e.left e.right e.property.2.2 0 h.start
  have bd : E ≤ Gain U K*q := (ep.trans lower).trans al.right
  have x := distinct w
  constructor
  · intro t ht
    have v : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 h.start.2⟩
    have u := (scale_pair a w v).2.trans (mul_le_mul_of_nonneg_left al.right cp.le)
    refine (near_bound h hx hy x ht).trans ((add_le_add (mul_le_mul_of_nonneg_left u rp.le)
      (mul_le_mul_of_nonneg_left bd (by norm_num))).trans ?_)
    exact le_trans (by ring_nf;exact le_rfl) (mul_le_mul_of_nonneg_right size.smooth qp.le)
  have l := h.pq e
  refine kernel_cost h hx hy cx cy x eq (div_pos l cp) (fun _ ht => (scale_pair a w ht).1)
    hb s₀ ?_
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  have f := mul_le_mul_of_nonneg_right size.sharp l.le
  have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right al.left cp.le) (a₀_pos B r).le
  exact u.trans (le_trans (by ring_nf;exact le_rfl) f)

include ok light buf in
lemma normal (w : name e = s(i,j)) (z : Test P i j K p q)
    (hb : 0 < b) (s₀ : s ≤ P.t₁) :
    base μ P.N ≤ p*q ∧ Aligned U K e q ∧ Speed B P X Y C q ∧ Tight B X Y s E b (C/q) := by
  obtain ⟨al,pay⟩ := aligned ok h buf light iso (z.label w)
  exact ⟨pay,al,finer h iso hx hy cx cy ep size w al
    (to_pair w (ok.light_eq h light)) hb s₀⟩

end Residence

end
end CoulombR3.Section3.TwoChords
