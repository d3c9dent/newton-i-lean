import CoulombR3.Section3.RestoreUniform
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
variable {N α β γ σ : ℝ}

variable {η X r f : ℝ} {p : LocalTestParams}

def F₁ (w : Coordinates.Range) : ℝ := 4*(1+1+2*bulkK0 w.β)+12
lemma F₁_pos (w : Coordinates.Range) : 0 ≤ F₁ w := by unfold F₁; positivity
lemma envelope1 (w : Coordinates.Range) (a : 0 ≤ Y) (dp : 0 < D) (n1 : 1 < N) (rx : 1 ≤ r)
    (b : width D N ≤ r) (m : R η N ≤ X) (y : Y * drag v N ≤ X) :
    firstFee w η v Y D N ≤ F₁ w*(r*X) := by
  have wp : 0 ≤ width D N := by unfold width; positivity [Real.log_pos n1]
  have l := Rp η (zero_lt_one.trans n1)
  have u : unitCost η v Y N ≤ 12*X := by unfold unitCost; linarith
  have p : 0 ≤ unitCost η v Y N := by unfold unitCost drag; positivity
  have j : restFee w η N (width D N) ≤ (1+1+2*bulkK0 w.β)*(r*X) := by
    unfold restFee
    rw [← mul_assoc]
    apply mul_le_mul _ m l.le (by positivity)
    linarith only [b,rx,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (bulkK0 w.β)) (sub_nonneg.mpr rx)]
  unfold firstFee F₁
  linarith only [j,mul_le_mul b u p (zero_le_one.trans rx)]

def F₂ (w : Coordinates.Range) (B : ExtendedBackground) (K C : ℝ) :=
  F₁ w + (gain (2*K)*(2*F₁ w+2*B.L0)*K+2) +
  (F₁ w+(2+B.L0)*(coeffSlow B C*(2*F₁ w+1))+B.L0*C)

lemma rise (x : 0 ≤ X) (a : 1 ≤ r) : X ≤ r*X := le_mul_of_one_le_left x a

lemma envelope (w : Coordinates.Range) (B : ExtendedBackground) {K : ℝ}
    (k : 0 ≤ K) (c : 0 ≤ C) (a : 0 ≤ Y) (dp : 0 < D) (n1 : 1 < N)
    (rx : 1 ≤ amp v N) (xx : 0 ≤ X) (b : width D N ≤ amp v N) (m : R η N ≤ X)
    (y : Y * drag v N ≤ X) (s : scale v N * Y ≤ X) (z : Y*hν p N ≤ X) :
    combined w B p K C D η v Y N ≤ F₂ w B K C * (amp v N*(amp v N*X)) := by
  let r := amp v N
  let F := firstFee w η v Y D N
  let R := r*(r*X)
  have h := envelope1 w a dp n1 rx b m y
  have f := F₁_pos w
  have l := B.hL0
  have d := coeffSlow_pos B c
  have g : 0 ≤ gain (2*K) := by unfold gain; positivity
  have p₁ := rise xx rx
  have p₂ : r*X ≤ R := rise (xx.trans p₁) rx
  have u : F ≤ F₁ w * R := h.trans (mul_le_mul_of_nonneg_left p₂ f)
  have q : matchFee B p K F Y N ≤ (gain (2*K)*(2*F₁ w+2*B.L0)*K+2)*R := by
    have t : 2*F + 2*(B.L0*Y)*hν p N ≤ (2*F₁ w+2*B.L0)*R := by
      linarith only [u,mul_le_mul_of_nonneg_left (z.trans (p₁.trans p₂)) l]
    have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t g) k
    unfold matchFee radiusFee
    linarith only [j,z.trans (p₁.trans p₂)]
  have t : slowNorm B C F Y v N ≤ coeffSlow B C*(2*F₁ w+1)*R := by
    have q : 2*F + scale v N * Y ≤ (2*F₁ w+1)*(r*X) := by
      change F ≤ F₁ w * (r*X) at h
      linarith only [h,s.trans p₁]
    unfold slowNorm
    change coeffSlow B C*r*_ ≤ _
    apply (mul_le_mul_of_nonneg_left q (mul_nonneg d.le (zero_le_one.trans rx))).trans
    unfold R; exact le_of_eq (by ring)
  have i : slowFee B C F Y v N ≤ (F₁ w+(2+B.L0)*(coeffSlow B C*(2*F₁ w+1))+B.L0*C)*R := by
    unfold slowFee
    linarith only [u,mul_le_mul_of_nonneg_left t (show 0 ≤ 2+B.L0 by positivity),
      mul_le_mul_of_nonneg_left (s.trans (p₁.trans p₂)) (mul_nonneg l c)]
  unfold combined F₂
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add u q) i

end
end CoulombR3.Section3.Restoration
