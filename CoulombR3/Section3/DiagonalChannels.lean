import CoulombR3.Section3.DiagonalFibre
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior
variable {r : Rules V} {J D : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
  {k : Kernel V} {s T C L U : ℝ} {w : Sym2 V → ℝ}

def inner (r : Rules V) (D : Family V) := D ∩ edges r.H

def bands (r : Rules V) (R : ℕ) :=
  Finset.range (r.n+1) ×ˢ Finset.range (R - exteriorRank r.F r.H+1)

def band (r : Rules V) (D : Family V) := ((outer r D).card,grade r D)

def channel (r : Rules V) (J : Family V) (R n j : ℕ) :=
  (permitted r J R).filter fun D => band r D = (n,j)

lemma Along.band_mem (tr : Along r J P) {R : ℕ} (h : D ∈ permitted r J R) :
    band r D ∈ bands r R := by
  obtain ⟨_,card,rank⟩ := Finset.mem_filter.mp h
  have le := tr.rank_base (allowed_subset h)
  apply Finset.mem_product.mpr
  unfold band grade
  simp only [Finset.mem_range]
  omega

lemma Along.channel_image (tr : Along r J P) (R n j : ℕ) :
    (channel r J R n j).image (fun D => (outer r D,inner r D)) ⊆
      bags r J n j ×ˢ (inner r J).powerset := by
  intro p hp
  obtain ⟨D,h,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨m,q⟩ := Finset.mem_filter.mp h
  have sub := allowed_subset m
  have le := tr.rank_base sub
  have x : (outer r D).card = n := congrArg Prod.fst q
  have y : edgeRank r D - exteriorRank r.F r.H = j := congrArg Prod.snd q
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.sdiff_subset_sdiff sub (Finset.Subset.refl _)),x,?_⟩,
    Finset.mem_powerset.mpr (Finset.inter_subset_inter sub (Finset.Subset.refl _))⟩
  rw [rank_outer]
  omega

lemma split_inj (r : Rules V) : Function.Injective (fun D => (outer r D,inner r D)) := by
  have join (D : Family V) : outer r D ∪ inner r D = D := by
    ext e
    simp only [outer,inner,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  intro D E h
  rw [← join D,← join E,show outer r D = outer r E from congrArg Prod.fst h,
    show inner r D = inner r E from congrArg Prod.snd h]

lemma Along.channel_sum (tr : Along r J P) (R n j : ℕ) (f : Family V → ℝ≥0∞) :
    ∑ D ∈ channel r J R n j, f (outer r D) ≤ 2 * ∑ D ∈ bags r J n j, f D := by
  let g := fun p : Family V × Family V => f p.1
  have q := Finset.sum_le_sum_of_subset_of_nonneg (f:=g)
    (tr.channel_image R n j) (fun _ _ _ => bot_le)
  rw [Finset.sum_image (split_inj r).injOn,Finset.sum_product] at q
  apply q.trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D _
  simp only [g,Finset.sum_const,nsmul_eq_mul]
  have le : (inner r J).powerset.card ≤ 2 := by
    rw [Finset.card_powerset]
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) tr.oneInternal).trans_eq (pow_one _)
  exact mul_le_mul' (by exact_mod_cast le) le_rfl

lemma Along.terminal_price (tr : Along r J P)
    (B Y : ℝ≥0∞) {R n j : ℕ} (h : D ∈ channel r J R n j) :
    price (atLimit r) B Y D = if limitHit r true n j then Y else B := by
  obtain ⟨m,q⟩ := Finset.mem_filter.mp h
  have x : (outer r D).card = n := congrArg Prod.fst q
  have y : grade r D = j := congrArg Prod.snd q
  unfold price
  rw [propext (tr.limit_iff (allowed_subset m)),x,y]

def joinedWeight (w v : Sym2 V → ℝ) (e : Sym2 V) := Real.sqrt (w e * v e)

lemma join_bags {R : ℕ} {N c ε α : ℝ} {v : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hv : ∀ e, 0 ≤ v e)
    (x : BagBound r J R N c ε α w) (y : BagBound r J R N c ε α v) :
    BagBound r J R N c ε α (joinedWeight w v) := by
  intro n hn j hj
  let A := bags r J n j
  let W := fun D : Family V => ∏ e ∈ D, w e
  let Z := fun D : Family V => ∏ e ∈ D, v e
  have p (D) : 0 ≤ W D := Finset.prod_nonneg fun e _ => hw e
  have q (D) : 0 ≤ Z D := Finset.prod_nonneg fun e _ => hv e
  have eq (D : Family V) : ∏ e ∈ D, joinedWeight w v e = Real.sqrt (W D * Z D) := by
    unfold W Z joinedWeight
    rw [← Finset.prod_mul_distrib,Real.sqrt_prod _ (fun i _ => mul_nonneg (hw i) (hv i))]
  simp_rw [eq]
  have nn := (Finset.sum_nonneg (s:=A) (fun D _ => p D)).trans (x n hn j hj)
  apply (sum_sqrt_mul_le_sqrt_mul_sum A W Z (fun D _ => p D) (fun D _ => q D)).trans
  exact (Real.sqrt_le_sqrt (mul_le_mul (x n hn j hj) (y n hn j hj)
    (Finset.sum_nonneg fun D _ => q D) nn)).trans_eq (Real.sqrt_mul_self nn)

def chargeFactor (C L U T : ℝ) (R n : ℕ) := front C U T R * perEdge C L ^ n * walkLn R n T

lemma front_nn (C T : ℝ) (R : ℕ) (hu : 0 ≤ U) : 0 ≤ front C U T R := by
  unfold front
  positivity

lemma channel_cost (tr : Along r J P) (env : Envelope r J k s C L U w)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (R n j : ℕ) (B Y : ℝ≥0∞) :
    ∑ D ∈ channel r J R n j, fibreWeight D k s * price (atLimit r) B Y D ≤
      2 * ENNReal.ofReal (chargeFactor C L U T R n *
        (∑ D ∈ bags r J n j, ∏ e ∈ D, w e)) * (if limitHit r true n j then Y else B) := by
  have nn : 0 ≤ chargeFactor C L U T R n :=
    mul_nonneg (mul_nonneg (front_nn _ _ _ hu) (pow_nonneg (by unfold perEdge; positivity) _))
      (walkLn_nonneg _ _ (hs.trans ht))
  let f := fun D : Family V => ENNReal.ofReal (chargeFactor C L U T R n * ∏ e ∈ D, w e)
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun D _ => mul_nonneg nn
    (Finset.prod_nonneg fun e _ => hw e))]
  apply le_trans _ (mul_le_mul' (tr.channel_sum R n j f) le_rfl)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D m
  rw [tr.terminal_price B Y m]
  apply mul_le_mul' _ le_rfl
  obtain ⟨mem,q⟩ := Finset.mem_filter.mp m
  have x : (outer r D).card = n := congrArg Prod.fst q
  have cost := fibre_cost tr (allowed_subset mem) env hc hl hu hw hs ht R
  rw [x] at cost
  exact cost

end
end CoulombR3.Section3.Diagonal
