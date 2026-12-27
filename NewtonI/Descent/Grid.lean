import NewtonI.Descent.Hit

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Descent
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Physical Trial Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t : ℝ}

def distance (m q d : ℝ) := m / (q^2*d)
def freq (bg : Background) (m p : ℝ) := 2 * arcConst bg * fall m p / p
def price (bg : Background) := 2 * arcConst bg * pairFee (2*bg.M) (radius bg)

lemma distance_pos (hm : 0 < m) (hq : 0 < q) (hd : 0 < d) : 0 < distance m q d :=
  div_pos hm (by positivity)

lemma freq_pos (bg : Background) (hm : 0 < m) (hp : 0 < p) : 0 < freq bg m p :=
  div_pos (mul_pos (mul_pos (by norm_num) (arcConst_pos bg))
    (Real.sqrt_pos.mpr (by positivity))) hp

lemma class_range {Q r θ : ℝ} (hm : 0 < m) (hr : 0 < r) (hu : 0 < Q)
    (hd : 0 < d) (eq : θ = m*r⁻¹/Q^2)
    (lo : q/2 ≤ Q) (hi : Q ≤ q) (ll : d/2 ≤ θ) (hh : θ ≤ d) :
    distance m q d ≤ r ∧ r ≤ 8*distance m q d := by
  have hq := hu.trans_le hi
  rw [eq] at ll hh
  have top := (div_le_iff₀ (by positivity : 0 < Q^2)).mp hh
  have bottom := (le_div_iff₀ (by positivity : 0 < Q^2)).mp ll
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hi 2) hd.le
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 2) hd.le
  have x : m*r⁻¹ ≤ q^2*d := by linarith only [top,a]
  have y : q^2*d ≤ 8*(m*r⁻¹) := by linarith only [bottom,b]
  unfold distance
  rw [div_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [← div_eq_mul_inv,div_le_iff₀ hr] at x
  rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hr] at y
  constructor <;> linarith only [x,y]

lemma speed_cap (hm : 0 < m) (hq : 0 < q) (hd : 1 ≤ d) :
    q ≤ fall m (distance m q d) := by
  have dd : 0 < d := by linarith
  apply Real.le_sqrt_of_sq_le
  unfold distance
  rw [inv_div, mul_div_cancel₀ _ hm.ne']
  exact le_mul_of_one_le_right (sq_nonneg q) hd

lemma sample_grid (ha : 0 ≤ a) (hb : b ≤ 1) (hk : 0 < K)
    (h : K⁻¹ ≤ b-a) :
    ∃ i ∈ Finset.range ⌊K⌋₊, ((i:ℝ)+1)/K ∈ Icc a b := by
  let j := ⌊a*K⌋₊
  have jl : (j:ℝ) ≤ a*K := Nat.floor_le (by positivity)
  have ju : a*K < (j:ℝ)+1 := Nat.lt_floor_add_one _
  rw [← one_div,div_le_iff₀ hk] at h
  have z : (j:ℝ)+1 ≤ b*K := by linarith
  refine ⟨j,Finset.mem_range.mpr ?_,(le_div_iff₀ hk).mpr ju.le,(div_le_iff₀ hk).mpr z⟩
  apply Nat.le_floor
  push_cast
  exact z.trans (mul_le_of_le_one_left hk.le hb)

lemma fall_newtime (R : Trial A) (e : Edge A.n) :
    fall R.N⁻¹ (R.G.p e) = R.newtimeScale e := by
  have h := R.nn
  have u := R.G.pp e
  rw [fall,← mul_inv,Real.sqrt_inv,Real.sqrt_eq_rpow,← Real.rpow_neg (by positivity)]
  unfold newtimeScale
  congr 1
  ring

theorem grid_traverse (s : R.Stopped) (hd : R.deep e) (hm : Matches bg A A.n)
    (hp : 0 < p) (hl : p ≤ R.G.p e) :
    ∃ i ∈ Finset.range ⌊freq bg R.N⁻¹ p⌋₊,
      ((i:ℝ)+1) / freq bg R.N⁻¹ p ∈ R.traverse s hd := by
  have h := R.nn
  have c : (R.arc s hd.1).C = arcConst bg := by
    rw [R.arc_C,hm.2.2.1,hm.2.2.2.1,arcConst]
  apply sample_grid (R.traverseStart_spec s hd).1.1
    (((R.G.nearest e).2.trans R.P.duration).trans A.D.B.hT_le_one)
    (freq_pos bg (by positivity) hp)
  apply le_trans _ (R.traverse_deep_length s hd)
  have f : R.newtimeScale e ≤ fall R.N⁻¹ p := by
    rw [← fall_newtime]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (inv_anti₀ hp hl) (by positivity))
  have hp₀ := R.newtimeScale_pos e
  have cc := arcConst_pos bg
  rw [freq,inv_div,c]
  exact div_le_div₀ (R.G.pp e).le hl (by positivity)
    (mul_le_mul_of_nonneg_left f (by positivity))

lemma phaseFee_pos (h : 0 < M) : 0 < phaseFee M := by
  have t := Pair.ballC_pos
  unfold phaseFee
  positivity

lemma pairFee_pos (h : 0 < M) (k : 0 < K) : 0 < pairFee M K := by
  have t := Pair.ballC_pos
  have v := phaseFee_pos h
  unfold pairFee
  positivity

lemma price_pos (bg : Background) : 0 < price bg :=
  mul_pos (mul_pos (by norm_num) (arcConst_pos bg))
    (pairFee_pos (by linarith [bg.hM]) (radius_pos bg))

lemma fee_eq (bg : Background) (hm : 0 < m) (hq : 0 < q) (hd : 0 < d)
    (eq : p = distance m q d) :
    freq bg m p * (pairFee (2*bg.M) (radius bg) * p^3 * q^2 * fall m p) =
      price bg * m^2/d := by
  have hp := eq.symm ▸ distance_pos hm hq hd
  have hq' : p*q^2*d = m := by rw [eq,distance]; field_simp
  rw [freq,price]
  calc
    _ = 2 * arcConst bg * pairFee (2*bg.M) (radius bg) * p^2 * q^2 *
        (fall m p)^2 := by field_simp
    _ = _ := by
      rw [fall_sq hm.le hp]
      field_simp
      linear_combination arcConst bg * pairFee (2*bg.M) (radius bg) * hq'

/-- One dyadic speed and depth cell, summed over the whole deterministic
clock grid. The constant is independent of the cutoff and of A₀. -/
theorem deep_cost (bg : Background) (hm : 0 < m) (hq : 0 < q) (hd : 1 ≤ d)
    (eq : p = distance m q d) :
    (⌊freq bg m p⌋₊ : ℝ≥0∞) * volume (target m p q (2*bg.M) (radius bg)) ≤
      ENNReal.ofReal (price bg * m^2/d) := by
  have dd := zero_lt_one.trans_le hd
  have hp : 0 < p := eq.symm ▸ distance_pos hm hq dd
  have hb : q ≤ fall m p := eq.symm ▸ speed_cap hm hq hd
  have f := freq_pos bg hm hp
  have floor : (⌊freq bg m p⌋₊ : ℝ≥0∞) ≤ ENNReal.ofReal (freq bg m p) := by
    simpa using ENNReal.ofReal_le_ofReal (Nat.floor_le f.le)
  have hm' := target_volume hm.le hp (by linarith [bg.hM] : 0 ≤ 2*bg.M)
    hq.le hb (radius_pos bg).le
  apply (mul_le_mul' floor hm').trans
  rw [← ENNReal.ofReal_mul f.le,fee_eq bg hm hq dd eq]
end
end NewtonI.Descent

