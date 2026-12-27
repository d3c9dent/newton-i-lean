import NewtonI.Diagonal.CommonSeries
import NewtonI.Diagonal.Uniform

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 4000000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
open CoulombR3.Section3 CoulombR3.Section3.Exterior CoulombR3.Section3.Diagonal
open NewtonI.Diagonal
set_option maxRecDepth 4000
variable {A : Cover.Family} (R : Trial A) (S : Trial A)
variable {P : Ranks} {H : (Complete A.n).Subgraph}
variable {c B α ε : ℝ}

lemma rulesOf_g :
    (rulesOf (R := R) (H := H) (P := P) (R.marked P.ν) c).g =
      firstRank (K := P.K) (by have := P.hk; omega) P.δ (-30) :=
  rfl

/-- The other history's bag bound, rewritten onto the reference rules and
raised to the reference rate. -/
lemma restrictedBagBound_other
    {Fref Fother : Finset (PairId A.n)} {J : Family (Fin A.n)}
    {x y : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y}
    {w : PairId A.n → ℝ} {G : ℕ}
    (hN : R.N = S.N) (hc : H.Connected)
    (tr : Along (rulesOf (R := R) (H := H) (P := P) Fref c) J Q)
    (hFref : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) Fref c) J,
      e ∉ Fref)
    (hFother : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) Fref c) J,
      e ∉ Fother)
    (hle : exteriorRank Fref H ≤ exteriorRank Fother H)
    (hG : exteriorRank Fother H < G)
    (hαR : α * (P.r : ℝ) < 1) (ha : 0 < α) (he : 0 ≤ ε)
    (hN1 : 1 ≤ R.N)
    (bag : BagBound (rulesOf (R := S) (H := H) (P := P) Fother c)
      J P.r S.N c ε α w) :
    RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fref c)
      J P.r G R.N c ε α w := by
  intro n hn j hj
  have hjR : j ≤ P.r := by omega
  have hbags := bags_eq_of_outer_unmarked (R := R) (S := S) (H := H) (P := P)
    (c := c) (FR := Fref) (FS := Fother) (J := J) (n := n) (j := j) (Q := Q)
    hN tr hc hFref hFother
  have hleg : j ≤ P.r - exteriorRank Fother H := by omega
  have hb := bag n (by simpa [rulesOf, hN] using hn) j hleg
  have hrate := rate_le_reference
    (rRef := rulesOf (R := R) (H := H) (P := P) Fref c)
    (rOther := rulesOf (R := S) (H := H) (P := P) Fother c)
    (ε := ε) (α := α) (R := P.r) (j := j)
    (by simp [rulesOf]) (by simp [rulesOf]) hle hjR hαR ha he
    P.hk P.hd P.hu
  have hpow : R.N ^ rate (rulesOf (R := S) (H := H) (P := P) Fother c) true ε α j ≤
      R.N ^ rate (rulesOf (R := R) (H := H) (P := P) Fref c) true ε α j :=
    Real.rpow_le_rpow_of_exponent_le hN1 hrate
  have hsum :
      ∑ D ∈ bags (rulesOf (R := R) (H := H) (P := P) Fref c) J n j, ∏ e ∈ D, w e =
        ∑ D ∈ bags (rulesOf (R := S) (H := H) (P := P) Fother c) J n j, ∏ e ∈ D, w e := by
    rw [hbags]
  rw [hsum]
  refine hb.trans ?_
  have hexp : 0 ≤ Real.exp (203 * (n : ℝ) / c) := (Real.exp_pos _).le
  have hN : S.N = R.N := hN.symm
  rw [hN]
  exact mul_le_mul_of_nonneg_left hpow hexp

/-- Right-history restricted bag bound on the reference rules. -/
lemma restrictedBagBound_right
    {Fref Fother : Finset (PairId A.n)} {J : Family (Fin A.n)}
    {x y : Fin A.n} {Q : (⊤ : SimpleGraph (Fin A.n)).Walk x y}
    {w : PairId A.n → ℝ} {G : ℕ}
    (hN : R.N = S.N) (hc : H.Connected)
    (tr : Along (rulesOf (R := R) (H := H) (P := P) Fref c) J Q)
    (hFref : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) Fref c) J,
      e ∉ Fref)
    (hFother : ∀ e ∈ Diagonal.outer (rulesOf (R := R) (H := H) (P := P) Fref c) J,
      e ∉ Fother)
    (hle : exteriorRank Fref H ≤ exteriorRank Fother H)
    (hG : exteriorRank Fother H < G)
    (hαR : α * (P.r : ℝ) < 1) (ha : 0 < α) (he : 0 ≤ ε)
    (hN1 : 1 ≤ R.N)
    (bag : BagBound (rulesOf (R := S) (H := H) (P := P) Fother c)
      J P.r S.N c ε α w) :
    RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fref c)
      J P.r G R.N c ε α w :=
  restrictedBagBound_other (R := R) (S := S) (H := H) (P := P)
    hN hc tr hFref hFother hle hG hαR ha he hN1 bag

lemma restrictedBagBound_left
    {Fref : Finset (PairId A.n)} {J : Family (Fin A.n)} {G : ℕ}
    (hG : exteriorRank Fref H < G)
    (bag : BagBound (rulesOf (R := R) (H := H) (P := P) Fref c)
      J P.r R.N c ε α R.eventW) :
    RestrictedBagBound (rulesOf (R := R) (H := H) (P := P) Fref c)
      J P.r G R.N c ε α R.eventW :=
  restricted_of_bagBound hG bag

lemma join_restricted {r : Rules (Fin A.n)} {J : Family (Fin A.n)} {G : ℕ}
    {N : ℝ} {w v : Sym2 (Fin A.n) → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hv : ∀ e, 0 ≤ v e)
    (x : RestrictedBagBound r J P.r G N c ε α w)
    (y : RestrictedBagBound r J P.r G N c ε α v) :
    RestrictedBagBound r J P.r G N c ε α (joinedWeight w v) := by
  intro n hn j hj
  let bagsj := bags r J n j
  let W := fun D : Family (Fin A.n) => ∏ e ∈ D, w e
  let Z := fun D : Family (Fin A.n) => ∏ e ∈ D, v e
  have p (D) : 0 ≤ W D := Finset.prod_nonneg fun e _ => hw e
  have q (D) : 0 ≤ Z D := Finset.prod_nonneg fun e _ => hv e
  have eq (D : Family (Fin A.n)) :
      ∏ e ∈ D, joinedWeight w v e = Real.sqrt (W D * Z D) := by
    unfold W Z joinedWeight
    rw [← Finset.prod_mul_distrib,
      Real.sqrt_prod _ (fun i _ => mul_nonneg (hw i) (hv i))]
  simp_rw [eq]
  have nn := (Finset.sum_nonneg (s := bagsj) (fun D _ => p D)).trans (x n hn j hj)
  apply (sum_sqrt_mul_le_sqrt_mul_sum bagsj W Z (fun D _ => p D) (fun D _ => q D)).trans
  exact (Real.sqrt_le_sqrt (mul_le_mul (x n hn j hj) (y n hn j hj)
    (Finset.sum_nonneg fun D _ => q D) nn)).trans_eq (Real.sqrt_mul_self nn)

end
end NewtonI.Physical.Trial
