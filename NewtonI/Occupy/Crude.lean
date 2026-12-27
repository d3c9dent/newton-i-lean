import NewtonI.Occupy.Kernel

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

set_option maxHeartbeats 350000
include field c x₀ y₀ a b₁ xn s₀ in
lemma crude : Speed B P X Y C 1 ∧
    Tight B X Y s (thick μ P.N) (thin μ P.N) (C*P.N^(1/3:ℝ)) := by
  have r := field.room
  have u := r.ready.wallet_one
  have w := key_make xn
  have b := field.no_binary (e:=Edge.make xn) (.inl (touch w a b₁).1)
  constructor
  · intro t ht
    have h : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le ht.2 P.P.origin⟩
    have k : P.Cvel ≤ wallet bg A.b^8 := (P.vel_b r.trace).trans
      ((Anchor.wallet_mono bg A.b1).trans (le_self_pow₀ u (by decide)))
    have e : thick μ P.N ≤ wallet bg A.b^6 := r.small_error.trans
      ((Real.rpow_le_one_of_one_le_of_nonpos P.one (by norm_num)).trans (one_le_pow₀ u))
    refine (near_bound x₀ y₀ ht).trans ((add_le_add
      ((field.velocity a b₁ h).trans (mul_le_mul_of_nonneg_left k (by norm_num)))
      (mul_le_mul_of_nonneg_left e (by norm_num))).trans ?_)
    simpa only [mul_one] using (r.scale_pays 1 zero_le_one).trans (mul_le_mul_of_nonneg_right c zero_le_one)
  refine kernel_cost (C:=C*P.N^(1/3:ℝ)) (e:=Edge.make xn) r w x₀ y₀ s₀ b (Real.rpow_pos_of_pos P.nn (-(1/3:ℝ)))
    (fun t h => by rw [←neg_div]; exact (P.G.path (Edge.make xn)).scale_lower t h) ?_
  rw [mul_assoc,←Real.rpow_add P.nn,add_neg_cancel,Real.rpow_zero,mul_one]
  exact r.factor_le.trans ((pow_le_pow_right₀ u (by decide : 2 ≤ 16)).trans c)

end
end NewtonI.TwoChords.Residence

