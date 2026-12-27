import NewtonI.Plain.Exponent

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Plain
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}

variable {t : Entry bg h₀ g H} {d : Badge A t} {D₀ : Full A.n} {f₀ : ℕ → ℝ}
variable {δ : ℝ} {Z : Set (TreeVolume.Config (Ed t.q))} {z : TreeVolume.Config (Ed t.q)}
open Coarse
open FirstEquality (power)
variable {F : NewtonBackground} {J : ℝ≥0∞}
variable (al : Allow ch a A.n) (m : Physical.Matches bg A A.n) (b : A.b = (qChoice bg err h₀).b A.n)
  (f : Quote A.D.B ch Mp C₀ a J)

def marginal (ch : FixedChoice bg err h₀) (Mp : ℕ) (J : ℝ≥0∞) (t : Entry bg h₀ g H) :=
  (J^Fintype.card H.verts)^2 * min (power A.n (3*dg bg err/2 + gain bg g))
    (power A.n (3*dg bg err/2) *
      ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B)))

lemma debit_mono (t : Entry bg h₀ g H) {x y : ℝ≥0∞} (h : x ≤ y) :
    debit A ch Mp C₀ a δ t x ≤ debit A ch Mp C₀ a δ t y :=
  mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right h _) _) _) _

lemma Model.spend (u : Model ch Mp C₀ C a δ t d Q Z) (f : Quote A.D.B ch Mp C₀ a J) :
    photoLaw Q ch a δ t Z ≤ marginal ch Mp J t := by
  unfold marginal
  rcases le_total (power A.n (3 * dg bg err / 2 + gain bg g))
      (power A.n (3*dg bg err/2) *
        ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B))) with e|e
  · rw [min_eq_left e]
    exact u.reward f
  rw [min_eq_right e]
  exact u.secondary f

lemma price_finite (f : Quote F ch Mp C₀ a J) :
    0 < (basePrice J).toReal ∧ basePrice J ≠ ⊤ := by
  have lt : 0 < J := zero_lt_one.trans_le f.one
  exact ⟨ENNReal.toReal_pos (pow_ne_zero _ lt.ne') (ENNReal.pow_ne_top f.fin),ENNReal.pow_ne_top f.fin⟩

include al m b f in
lemma table (t : Entry bg h₀ g H) (band : Restore.Band bg δ)
    (sz : Fintype.card H.verts ≤ 101*blockCount A.n) :
    (Fintype.card (Badge A t):ℝ≥0∞) * debit A ch Mp C₀ a δ t (marginal ch Mp J t) ≤
      ENNReal.ofReal (entryFee (basePrice J).toReal (win bg err g) 2 (allowanceU bg Mp ch.B)
        (blockCount A.n) (encode ⟨H,t⟩)) := by
  let L := Fintype.card H.verts
  let v := Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B)
  let y := min (power A.n (3*dg bg err/2 + gain bg g))
    (power A.n (3*dg bg err/2) * ENNReal.ofReal v)
  have h := upfront al m b f t band y
  have u : 1 ≤ (A.n:ℝ) := by linarith only [al.ge]
  have p : 0 < (A.n:ℝ) := zero_lt_one.trans_le u
  have e := price_finite f
  rw [entryFee,ite_eq_left (show Fintype.card (encode ⟨H,t⟩).1 ≤ 101*blockCount A.n from sz)]
  change _ ≤ ENNReal.ofReal (((basePrice J).toReal/A.n)^L *
    min ((A.n:ℝ)^win bg err g) ((A.n:ℝ)^(2:ℝ)*v))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),div_eq_mul_inv,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal e.2]
  refine h.trans (mul_le_mul' le_rfl ?_)
  rcases le_total ((A.n:ℝ)^win bg err g) ((A.n:ℝ)^(2:ℝ)*v) with l|l
  · rw [min_eq_left l]
    exact (mul_le_mul' le_rfl (min_le_left ..)).trans
      ((power_plus p _ _).symm.le.trans (power_le u (winning t).1))
  rw [min_eq_right l,ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul' le_rfl (min_le_right ..)).trans ?_
  rw [← mul_assoc,← power_plus p]
  exact mul_le_mul' (power_le u (winning t).2) le_rfl

end
end NewtonI.Plain
