import CoulombR3.Section3.CoordinatesAdd
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


variable {V : Set (Fin n)}

variable {L : Layout V} {ha : 0 ≤ a} {A : Path a (Op (State n))}
    {g h : Force a V} {P P' η η' X Y : ℝ}

def pos (i : Fin n) : State n →L[ℝ] R3 :=
  (ContinuousLinearMap.fst ℝ R3 R3).comp (ContinuousLinearMap.proj i)
def vel (i : Fin n) : State n →L[ℝ] R3 :=
  (ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.proj i)
def sep (i j : Fin n) := pos i - pos j
lemma sep_val (i j : Fin n) (z : State n) : sep i j z = diff z i j := rfl

def pulse (p q : V) (F : Path a (Op R3)) : Path a (State n →L[ℝ] R3) :=
  ⟨fun t => (F t).comp (sep p q),F.continuous.clm_comp continuous_const⟩

def pair (p q : V) (F : Path a (Op R3)) : Force a V :=
  fun i => (if i = p then pulse p q F else 0) - (if i = q then pulse p q F else 0)

lemma pair_val (p q : V) (F : Path a (Op R3)) (i : V) (s : Seg a) (z : State n) :
    pair p q F i s z = (if i = p then F s (diff z p q) else 0) -
      (if i = q then F s (diff z p q) else 0) := by
  unfold pair
  split_ifs <;> rfl

theorem pair_acc (p q : V) (F : Path a (Op R3)) : Accelerations (pair p q F) := by
  intro i s v
  simp [pair_val,diff,fire_apply]

lemma pair_sum (p q : V) (F : Path a (Op R3)) (s : Seg a) (z : V → State n) :
    (∑ i, ‖pair p q F i s (z i)‖) ≤ ‖F s (diff (z p) p q)‖ + ‖F s (diff (z q) p q)‖ := by
  simp_rw [pair_val]
  apply (Finset.sum_le_sum (fun i _ => norm_sub_le _ _)).trans
  rw [Finset.sum_add_distrib]
  simp [apply_ite norm]

lemma pair_sum_le (p q : V) (F : Path a (Op R3)) (s : Seg a) (z : V → State n)
    {c : ℝ} (b : ∀ i : V, ‖F s (diff (z i) p q)‖ ≤ c) :
    (∑ i, ‖pair p q F i s (z i)‖) ≤ 2*c :=
  (pair_sum p q F s z).trans ((add_le_add (b p) (b q)).trans_eq (two_mul c).symm)

def Dominates (F : Path a (Op R3)) (k : ℝ → ℝ) :=
  ContinuousOn k (Icc 0 a) ∧ ∀ t : Seg a, ‖F t‖ ≤ k t

lemma Dominates.nonneg {F : Path a (Op R3)} {k} (h : Dominates F k)
    {t} (ht : t ∈ Icc 0 a) : 0 ≤ k t := (norm_nonneg _).trans (h.2 ⟨t,ht⟩)

theorem pair_envelope (p q : V) (F : Path a (Op R3)) (b : L.Bound ha A Y)
    {d : ℝ → ℝ} (i : IntegrableOn d (Icc 0 a)) (w : (∫ t in Icc 0 a, d t) ≤ η)
    (l : ∀ u, L.off a u → ∀ j x, ‖x‖ ≤ 1 → ∀ t ∈ Icc 0 a,
      ‖curve ha F t (diff (L.column ha A u j x t) p q)‖ ≤ d t * Y) :
    L.Cost ha A (pair p q F) 0 (2*η) Y := by
  let e := fun t => 2 * (d t * Y)
  have ie : IntegrableOn e (Icc 0 a) := (i.mul_const Y).const_mul 2
  have e0 : (∫ t in Icc 0 a, e t) ≤ 2*η*Y := by
    unfold e
    rw [integral_const_mul,integral_mul_const,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by gcongr) b.1
  refine ⟨?_,e,ie,e0,?_⟩
  · intro u hu j x hx
    rw [zero_add]
    have iz := L.green_int_time ha A u (fire j x)
    apply le_trans _ e0
    apply integral_mono_ae (mass_int ha (pair p q F) iz) ie
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact pair_sum_le p q F (projIcc 0 a ha t) (fun _ => L.column ha A u j x t)
      (fun _ => l u hu j x hx t ht)
  intro t ht x hx
  exact pair_sum_le p q F (projIcc 0 a ha t) (fun j => L.column ha A t j (x j) t)
    (fun j => l t ht j (x j) (hx j) t (Ioo_subset_Icc_self ht.1))

end
end CoulombR3.Section3.Coordinates
