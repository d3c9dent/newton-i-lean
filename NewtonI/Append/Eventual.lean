import NewtonI.Append.Relative

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

variable {K L : ℕ} {δ N c B α ε z : ℝ} {high : Prop}

theorem count_eventual (R : ℕ) (hc : 0 < c) (he : 0 < ε) (U : ℝ) (hu : 0 < U) :
    ∀ᶠ N : ℝ in atTop, let L := ⌈c*Real.log N⌉₊
      ((L+R+2:ℕ):ℝ) ≤ 2*c*Real.log N ∧
      ((cells (L+R+2) R).card:ℝ) * U ≤ N^ε := by
  let D := 2*c*((R:ℝ)+1)*U
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (((R:ℝ)+4)/c)),(isLittleO_log_rpow_atTop he).bound (inv_pos.mpr hd)]
    with N hn hs h
  have hl := Real.log_pos hn
  have hn' := zero_lt_one.trans hn
  have h1 := (div_le_iff₀ hc).mp hs
  have h2 := Nat.ceil_lt_add_one (mul_pos hc hl).le
  have h3 : (⌈c*Real.log N⌉₊:ℝ)+R+2+1 ≤ 2*c*Real.log N := by linarith
  simp only [Real.norm_eq_abs,abs_of_pos hl,abs_of_pos (Real.rpow_pos_of_pos hn' _)] at h
  have hh := (le_inv_mul_iff₀ hd).mp h
  dsimp only
  rw [cells_card]
  push_cast
  refine ⟨by linarith,?_⟩
  apply le_trans _ hh
  unfold D
  rw [show 2*c*((R:ℝ)+1)*U*Real.log N = 2*c*Real.log N*((R:ℝ)+1)*U by ring]
  gcongr

theorem scale_eventual (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (de : δ ≤ ε) (ha : α ≤ 1) (hg : α ≤ rankThreshold K δ 0 - rankThreshold K δ 1)
    (R : ℕ) (hp : 0 ≤ C) :
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
      Scale K R ⌈c*Real.log N⌉₊ δ N c B C α ε := by
  have he := hd.trans_le de
  let u := C+68*(R+1:ℝ)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((200*u+u^2)/ε),
    eventually_ge_atTop ((C+276)^2/ε)] with B hB hz hs
  have hb : 0 < B := by linarith
  have big : 200*B*u+u^2 ≤ ε*B^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hz) hb.le,
      mul_le_mul_of_nonneg_right hB (sq_nonneg u)]
  have st : (C+276)^2/B^2 ≤ ε := by
    rw [div_le_iff₀ (sq_pos_of_pos hb)]
    nlinarith only [(div_le_iff₀ he).mp hs,mul_le_mul_of_nonneg_right
      (show B ≤ B^2 from by nlinarith) he.le]
  have anti : StrictAnti (rankThreshold K δ) := strictAnti_nat_of_succ_lt
    fun i => sub_pos.mp (rank_step29 hk hd hu i).1
  have t₀ : rankThreshold K δ 0 ≤ 1+ε := by simpa [rankThreshold] using de
  intro c hc
  filter_upwards [eventually_gt_atTop (1:ℝ),count_eventual R hc he _ (Real.exp_pos
    (203*((R:ℝ)+2)/c))] with N hn h
  exact ⟨hn,hc,hb,hp,he,ha,fun j => (anti.antitone (Nat.zero_le j)).trans t₀,
    fun j hj => (anti.antitone (show 1 ≤ j from hj)).trans (by linarith),h.1,st,big,h.2⟩

end
end NewtonI.Append
