import NewtonI.Plain.Quote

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

def gain (bg : Background) (g : ℕ) :=
  if g = 0 then 0 else 13*nu bg*Gcut bg - (if g < Kh bg then d0 else 40)

variable (f : Quote F ch Mp C₀ a J) (u : Model ch Mp C₀ C a δ t d Q Z)
include f u

lemma Model.root_bound (h : -(1/2:ℝ)*(slots t).card ≤ gain bg g) :
    photoLaw Q ch a δ t Z ≤ (J ^ Fintype.card H.verts)^2 *
      power A.n (3*dg bg err/2 + gain bg g) := by
  rw [power_plus (show 0 < (A.n:ℝ) from Q.nn)]
  refine u.plain.trans ((mul_le_mul' (mul_le_mul' (f.edges t f.mass) (power_le (show 1 ≤ (A.n:ℝ) from Q.one) h))
    (mul_le_mul' (f.fixed t f.root) le_rfl)).trans_eq ?_)
  rw [sq]
  ac_rfl

omit u in
lemma Quote.from_price (t : Entry bg h₀ g H) (Q : Trial A) (r : ℕ)
    (h : 13*nu bg*Gcut bg - roughD0*r ≤ gain bg g) :
    price (fixedMass ch a) (nu bg) A.n H.edgeSet.ncard r (Gcut bg) ≤
      (J ^ Fintype.card H.verts)^2 * power A.n (3*dg bg err/2 + gain bg g) := by
  have e := dg_pos bg h₀
  exact mul_le_mul' ((f.full t f.rough).trans
    (le_self_pow₀ (one_le_pow₀ f.one) (by decide))) (power_le (show 1 ≤ (A.n:ℝ) from Q.one) (by linarith))

lemma Model.reward :
    photoLaw Q ch a δ t Z ≤ (J ^ Fintype.card H.verts)^2 *
      power A.n (3*dg bg err/2 + gain bg g) := by
  have s := slots_rank t
  have k : 0 ≤ 13*nu bg*(Gcut bg:ℝ) :=
    by have := nu_pos bg; positivity
  by_cases zero : g = 0
  · apply u.root_bound f
    rw [gain,if_pos zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  by_cases low : g < Kh bg
  · by_cases b : 0 < (omitted t.q).card
    · refine (u.one b).trans (f.from_price t Q 1 ?_)
      simp only [gain,if_neg zero,if_pos low,Nat.cast_one,mul_one]
      exact le_rfl
    apply u.root_bound f
    rw [gain,if_neg zero,if_pos low]
    have w : (1:ℝ) ≤ (slots t).card := by exact_mod_cast (show 1 ≤ (slots t).card by omega)
    norm_num [d0]
    linarith only [k,w]
  by_cases b : 100 ≤ (slots t).card
  · apply u.root_bound f
    rw [gain,if_neg zero,if_neg low]
    have w : (100:ℝ) ≤ (slots t).card := by exact_mod_cast b
    linarith only [k,w]
  unfold Kh at low
  refine (u.many (by omega)).trans (f.from_price t Q rStar ?_)
  change 13*nu bg*↑(Gcut bg) - roughD0*(rStar:ℝ) ≤ gain bg g
  rw [gain,if_neg zero,if_neg (show ¬g < Kh bg from low)]
  norm_num [roughD0,rStar]

lemma Model.secondary :
    photoLaw Q ch a δ t Z ≤ (J ^ Fintype.card H.verts)^2 *
      (power A.n (3*dg bg err/2) *
        ENNReal.ofReal (Counting.prob t.q.tree (blockCount A.n) (allowanceU bg Mp ch.B))) := by
  refine u.stamps.trans ((mul_le_mul' (mul_le_mul' (f.edges t f.bin) le_rfl)
    (mul_le_mul' (f.fixed t f.root) le_rfl)).trans_eq ?_)
  rw [sq]
  ac_rfl

end
end NewtonI.Plain

