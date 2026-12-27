import NewtonI.Start.Capped
import CoulombR3.Section2.DominantTrees

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Sym2
namespace NewtonI.Start
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open CoulombR3.Section3.Counting CoulombR3.Section3.Start Reduction
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 1200
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {F : NewtonBackground}
  {b σ ζ ν ξ α κ c δ : ℝ} {x : V → Pt} {w : Sym2 V → ℝ}
  {J : Finset (Sym2 V)} {e : Sym2 V}

lemma residual_exponent (g h j l : ℕ) (hz : ζ ≤ 1/100)
    (ha : 0 ≤ α) (ha' : α ≤ 1/100)
    (hh : 1 ≤ h) (hj : 2*j ≤ h) (hg : g ≤ h+2*j+l) :
    α*((g:ℝ)-1) + (ζ*j + heavy*l) ≤ premium * ((h:ℝ)-1) := by
  have v : (j:ℝ)+1 ≤ h := by exact_mod_cast (show j+1 ≤ h by omega)
  have u : (g:ℝ) ≤ h+2*j+l := by exact_mod_cast hg
  have j₀ := Nat.cast_nonneg (α:=ℝ) j
  have l₀ := Nat.cast_nonneg (α:=ℝ) l
  have a : α*((g:ℝ)-1) ≤ 1/100*((h:ℝ)-1+2*j+l) :=
    (mul_le_mul_of_nonneg_left (by linarith) ha).trans
      (mul_le_mul_of_nonneg_right ha' (by linarith))
  unfold heavy premium
  linarith [mul_le_mul_of_nonneg_right hz j₀]

lemma star_count (w : Sym2 V → ℝ) (H : ConnStampedSubgraph G (Fin m))
    (J : Finset (Sym2 V)) (hj : ∀ e ∈ J, N ^ heavy ≤ w e) :
    stampedRank J H.1 ≤ boostCount w N H.1.sub + 2*hot w N H.1.sub + cold w N H.1.sub := by
  have e : distinguishedCount J H.1 ≤ (peakSet w N (edges H.1.sub)).card := by
    rw [distinguishedCount,← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro f h
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h.1,hj _ h.2⟩
  have q := hot_split w N H.1.sub
  have c := hot_cold w N H.1.sub
  have r := (chord_count w H J).2
  omega

lemma fixed_power (hn : 1 ≤ N) (hz : ζ ≤ 1/100)
    (ha : 0 ≤ α) (ha' : α ≤ 1/100) (nn : ∀ e, 0 ≤ w e)
    (H : G.Subgraph) (g : ℕ)
    (p : 2 * hot w N H ≤ boostCount w N H)
    (q : g ≤ boostCount w N H + 2 * hot w N H + cold w N H)
    (he : e ∈ edges (kruskalForest w H)) (ht : N^heavy ≤ w e) :
    tilt29 N α 1 g * (capFactor (N^ζ) w H * ∏ i ∈ edges H, w i) ≤
      w e * ∏ i ∈ (edges (kruskalForest w H)).erase e, premiumWeight N (w i) := by
  let S := edges (kruskalForest w H)
  have hp := zero_lt_one.trans_le hn
  have d : e ∈ peakSet w N S := Finset.mem_filter.mpr ⟨he,ht⟩
  have p₀ : 1 ≤ (peakSet w N S).card := Finset.card_pos.mpr ⟨_,d⟩
  have u : peakSet w N (S.erase e) = (peakSet w N S).erase e := by
    ext i
    simp [peakSet,and_assoc]
  rw [exact_cap (by positivity) w nn,boosted_product hn,←mul_assoc,←mul_assoc,
    Finset.mul_prod_erase _ _ he,mul_comm _ (N^_)]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun i _ => nn i))
  rw [u,Finset.card_erase_of_mem d,Nat.cast_sub p₀,tilt29,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left (capped_product (ζ:=ζ) hn w nn (chords w H))
    (by positivity)).trans ?_
  rw [←Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hn (residual_exponent _ _ _ _ hz ha ha' p₀ p q)

end
end NewtonI.Start
