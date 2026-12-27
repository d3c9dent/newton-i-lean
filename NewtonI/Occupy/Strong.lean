import NewtonI.Occupy.Crude

open Set MeasureTheory Function Filter
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace NewtonI.TwoChords.Residence
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3 SimpleGraph CoulombR3.Section2.Sync TreeVolume
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Weights
open NewtonI.Coarse (phaseAt)
open NewtonI.Spread (Short shortTime)
open CoulombR3.Section3.TwoChords.Residence (geometric negative_time)

set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 95000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {V : Type} [Fintype V] [DecidableEq V] {n k m l : ℕ}
    {s t t' p q Q H W b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}

open NewtonI.Anchor (wallet mu₀ mu_gap nu_gap iota)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (base thick thin reserve reward trace_reward)
variable (m : Physical.Matches bg A A.n) (st : P.Stopped) (tr : P.traceSize) (li : P.light)
   (small : P.G.w e ≤ P.N^μ)
   (ha : P.passing e) (sh : P.G.θ e ≤ 1)
open scoped Sym2


open NewtonI.Timing
open CoulombR3.Section3.Coordinates.Replay
variable {D : Full A.n} {S : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}
  (r : Room bg P μ)

variable (field : Field bg P μ S o)
    (w : key e = s(i,j)) (a : i ∈ S) (b₁ : j ∈ S)
    (m₀ : some e ≠ o) (edge : TightEdge P e)
    (f₁ : first P o) (xn : i ≠ j)

variable [Short B] (x₀ : Admit B P μ i X) (y₀ : Admit B P μ j Y)
    (c : wallet bg A.b^16 ≤ C) (ck : K ≤ wallet bg A.b^6)
    (s₀ : s ≤ P.P.s)

set_option maxHeartbeats 370000
include r edge x₀ y₀ w c s₀ in
lemma strong (u : Aligned P e (wallet bg A.b) q) : Strong B P μ C X Y s q := by
  let W := wallet bg A.b
  have a : 1 ≤ W := r.ready.wallet_one
  have b : 0 < W := zero_lt_one.trans_le a
  have pq := u.pos
  constructor
  · intro t ht
    have h : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le ht.2 P.P.origin⟩
    have v := isolated_speed r.ready.stop edge.1 h edge.2.le
    rw [←(transport P w (max t 0)).2.1] at v
    have g : 2 * const A * P.G.Q e ≤ 2 * W^8 * q := by
      change _ ≤ 2 * W^(7+1) * q
      rw [pow_succ' W 7,mul_assoc,mul_assoc,mul_assoc W]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul r.coeff u.right (P.G.QQ e).le b.le) (by norm_num)
    refine (near_bound x₀ y₀ ht).trans ((add_le_add (v.trans g)
      (mul_le_mul_of_nonneg_left (r.small_error.trans u.min) (by norm_num))).trans ?_)
    exact (r.scale_pays _ pq.le).trans (mul_le_mul_of_nonneg_right c pq.le)
  refine kernel_cost (C:=C/q) r w x₀ y₀ s₀ edge.1.2 (div_pos pq (pow_pos b 9)) ?_ ?_
  · intro t ht
    apply (div_le_iff₀' (pow_pos b 9)).mpr
    rw [pow_succ W 8,mul_assoc]
    exact u.left.trans (mul_le_mul_of_nonneg_left (r.angles edge ht).1 (pow_pos b _).le)
  rw [div_mul_div_cancel₀ pq.ne']
  exact (le_div_iff₀ (pow_pos b 9)).mpr
    ((mul_le_mul_of_nonneg_right r.factor_le (pow_pos b 9).le).trans (by
       rw [←pow_add]; exact (pow_le_pow_right₀ a (by decide : 2 + 9 ≤ 16)).trans c))


end
end NewtonI.TwoChords.Residence

