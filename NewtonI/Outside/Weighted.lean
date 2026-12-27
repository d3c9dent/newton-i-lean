import NewtonI.Outside.Credit

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

/- Adapted from CoulombR3.Section3.ExternalCharge. These times belong
only to real force terms, even across a binary visit. -/
def productAt (k : Kernel V) (W : Edges V l) (t : Fin l → ℝ) :=
  (∏ j, k (W j) (t j)) * ENNReal.ofReal (orderedGapProd (List.ofFn t))

def weighted (k : Kernel V) (s : ℝ) (W : Edges V (l+1)) (f : ℝ → ℝ≥0∞) :=
  ∫⁻ t in orderedSimplex s (l+1), productAt k W t * f (t 0)

omit [Fintype V] in
lemma productAt_meas (k : Kernel V) (mk : ∀ e, Measurable (k e)) (W : Edges V l) :
    Measurable (productAt k W) := by
  exact (Finset.measurable_prod _ (fun i _ => (mk _).comp (measurable_pi_apply i))).mul
    (ENNReal.measurable_ofReal.comp (gap_cont l).measurable)

omit [Fintype V] in
lemma weighted_step (k : Kernel V) (mk : ∀ e, Measurable (k e)) (s : ℝ)
    (W : Edges V (l+1)) (e : Sym2 V)
    (f : ℝ → ℝ≥0∞) (mf : Measurable f) :
    weighted k s (Fin.cons e W : Edges V (l+2)) f = weighted k s W (fun t =>
      ∫⁻ u in Icc (0:ℝ) t, ENNReal.ofReal (t-u) * (k e u * f u)) := by
  unfold weighted
  rw [simplex_cons s (fun t => productAt k (Fin.cons e W : Edges V (l+2)) t * f (t 0)) ((productAt_meas k mk (Fin.cons e W : Edges V (l+2))).mul (mf.comp (measurable_pi_apply 0)))]
  apply setLIntegral_congr_fun (orderedSimplex_measurableSet ..)
  intro t _
  have mm : Measurable (fun u : ℝ => ENNReal.ofReal (t 0-u) * (k e u * f u)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).mul ((mk _).mul mf)
  dsimp only
  rw [← lintegral_const_mul _ mm]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro u hu
  have gap : orderedGapProd (List.ofFn (Fin.cons u t : Fin (l+2) → ℝ)) =
      (t 0-u)*orderedGapProd (List.ofFn t) := by
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [List.ofFn_succ, orderedGapProd, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  unfold productAt
  simp only [gap, ENNReal.ofReal_mul (sub_nonneg.mpr hu.2), Fin.prod_univ_succ,
    Fin.cons_succ,Fin.cons_zero]
  ring


omit [Fintype V] in
lemma initial (k : Kernel V) (s : ℝ) (W : Edges V 1) (f : ℝ → ℝ≥0∞) :
    weighted k s W f = ∫⁻ t in Icc (0:ℝ) s, k (W 0) t * f t := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have im : e '' orderedSimplex s 1 = Icc 0 s := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht.1 0
    · intro h
      exact ⟨fun _ => x,⟨fun _ => h,monotone_const⟩,rfl⟩
  rw [← im,← (volume_preserving_funUnique (Fin 1) ℝ).setLIntegral_comp_emb e.measurableEmbedding]
  unfold weighted
  apply lintegral_congr
  intro t
  simp [productAt,orderedGapProd]


end
end NewtonI.Outside
