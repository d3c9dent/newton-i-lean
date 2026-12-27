import NewtonI.Early.Hit
import NewtonI.Descent.Aggregate

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}
open Descent

def ticket (bg : Background) := 2 * arcConst bg * feeBox (W bg.L0) (boxSize bg)
lemma ticket_pos (bg : Background) : 0 < ticket bg := by
  have a := arcConst_pos bg
  have b := W_pos bg.L0
  have c := boxSize_pos bg
  have d := Pair.ballC_pos
  unfold ticket feeBox ringPrice
  positivity

lemma ticket_eq (bg : Background) (hm : 0 < m) (hq : 0 < q) (hd : 0 < d)
    (eq : p = distance m q d) :
    freq bg m p * (feeBox (W bg.L0) (boxSize bg) * p^3 * q^2 * fall m p) =
      ticket bg * m^2/d := by
  have hp := eq.symm ▸ distance_pos hm hq hd
  have hq' : p*q^2*d = m := by rw [eq,distance]; field_simp
  rw [freq,ticket]
  calc
    _ = 2 * arcConst bg * feeBox (W bg.L0) (boxSize bg) * p^2 * q^2 *
        (fall m p)^2 := by field_simp
    _ = _ := by
      rw [fall_sq hm.le hp]
      field_simp
      linear_combination arcConst bg * feeBox (W bg.L0) (boxSize bg) * hq'

/-- One dyadic speed and depth cell, summed over the whole deterministic
clock grid. The constant is independent of the cutoff and of A₀. -/
theorem early_cost (bg : Background) (hm : 0 < m) (hq : 0 < q) (hd : 1 ≤ d)
    (eq : p = distance m q d) :
    (⌊freq bg m p⌋₊ : ℝ≥0∞) * volume (window m p q (W bg.L0) (boxSize bg)) ≤
      ENNReal.ofReal (ticket bg * m^2/d) := by
  have dd := zero_lt_one.trans_le hd
  have hp : 0 < p := eq.symm ▸ distance_pos hm hq dd
  have hb : q ≤ fall m p := eq.symm ▸ speed_cap hm hq hd
  have f := freq_pos bg hm hp
  have floor : (⌊freq bg m p⌋₊ : ℝ≥0∞) ≤ ENNReal.ofReal (freq bg m p) := by
    simpa using ENNReal.ofReal_le_ofReal (Nat.floor_le f.le)
  have hm' := Early.box_volume hm hp (W_pos bg.L0).le (boxSize_pos bg).le hq.le hb
  apply (mul_le_mul' floor hm').trans
  rw [← ENNReal.ofReal_mul f.le,ticket_eq bg hm hq dd eq]

lemma pair_law (I : NewtonBackground) {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (select i j) (product I.seedLaw n) (product I.seedLaw 2) := by
  have : IsProbabilityMeasure I.seedLaw := I.hf_prob _ ⟨le_rfl,I.hT.le⟩
  let f : Fin 2 → Fin n := ![i,j]
  have u : Injective f := by
    intro a b eq
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij eq).elim
    · exact (hij eq.symm).elim
    · rfl
  have he : select i j = fun x k => x (f k) := by
    funext x k; fin_cases k <;> rfl
  rw [he]; exact product_project I.seedLaw u

lemma pair_density (I : NewtonBackground) {U : Set Two} (hu : MeasurableSet U) :
    product I.seedLaw 2 U ≤ cap I ^ 2 * volume U := by
  have x := under_cap I (V:=Fin 2)
    (p:=U.indicator (fun _ => 1)) (measurable_const.indicator hu)
  simp only [lintegral_indicator hu,setLIntegral_const,one_mul,Fintype.card_fin] at x
  exact x

lemma slice (I : NewtonBackground) (D : Setup) (e : Edge n)
    {U : Set Two} (hu : MeasurableSet U) (t : ℝ) :
    product I.seedLaw n {x | t ∈ Icc 0 D.B.T ∧ D.atTime t (select e.l e.r x) ∈ U} ≤
      cap I ^ 2 * volume U := by
  by_cases a : t ∈ Icc 0 D.B.T
  · have h := (D.fixed_cont a).measurable hu
    simp only [a,true_and]
    change product I.seedLaw n (select e.l e.r ⁻¹' (D.atTime t ⁻¹' U)) ≤ _
    rw [(pair_law I e.ne).measure_preimage h.nullMeasurableSet]
    exact (pair_density I h).trans (mul_le_mul_right (D.volume_le a _) _)
  simp [a]
end
end NewtonI.Early

