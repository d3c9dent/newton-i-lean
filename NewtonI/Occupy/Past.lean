import NewtonI.Occupy.Shell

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
    {s t t' p q Q H W a b d C R J₀ K N M E T u v δ μ θ : ℝ}
    {X Y Z : ℝ → PhasePoint} {J : Set ℝ} {w : ℕ → ℝ} {α : ℝ≥0∞}
    {x₁ x₂ v₁ v₂ : R3} {bg : Physical.Background} {err : ℝ} {h₀ : 0 < err}


def equivalent (P : Trial A) (i j : Fin A.n) :=
  P.P.qAt i j 0 ≤ 2 * (P.P.r i j 0 + ‖P.P.v i j 0‖)

lemma actual_neg (P : Trial A) (i j : Fin A.n) (ht : t ≤ 0) :
    (phaseAt P i t).1 - (phaseAt P j t).1 = P.P.y i j 0 + t • P.P.v i j 0 := by
  change _ = ((P.P.z 0 i).1-(P.P.z 0 j).1) + t • ((P.P.z 0 i).2-(P.P.z 0 j).2)
  simp only [phaseAt,max_eq_right ht,Restoration.castPin,min_eq_left ht,smul_sub]
  abel

lemma actual_pos (P : Trial A) (i : Fin A.n) (ht : 0 ≤ t) :
    phaseAt P i t = P.P.z t i := by
  simp [phaseAt,max_eq_left ht,Restoration.castPin,min_eq_right ht]

lemma residence (B : Coarse.Kit) [Short B] (st : P.Stopped) (lt : P.light)
    (nb : ¬ P.P.tiny e)
    (pq : 0 < q) (lo : ∀ t ∈ P.P.J, q ≤ P.P.qAt e.l e.r t)
    (eq : equivalent P e.l e.r) (p : ℝ) (hp : 0 < p) :
    volume {t ∈ Icc (-B.Tbar) P.P.s | ‖(phaseAt P e.l t).1 - (phaseAt P e.r t).1‖ ≤ p} ≤
      ENNReal.ofReal ((20+2*P.Cdist)*p/q) := by
  have h₁ := negative_time (P.P.y e.l e.r 0) (P.P.v e.l e.r 0) hp pq
    ((lo _ P.P.zero).trans eq)
  have h₂ := positive_time (P.G.path e) P.dist_pos (P.distfn st lt nb) pq lo p hp
  have cp := P.dist_pos
  rw [add_mul,add_div,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono ?_) ((measure_union_le ..).trans (add_le_add h₁ h₂))
  rintro t ⟨⟨a,b⟩,l⟩
  rcases le_total t 0 with v|v
  · rw [actual_neg P _ _ v] at l
    exact .inl ⟨⟨(neg_le_neg (B.span.trans (shortTime B))).trans a,v⟩,l⟩
  rw [actual_pos P _ v,actual_pos P _ v] at l
  exact .inr ⟨⟨v,b⟩,l⟩

def Small (J : Set ℝ) (X Y : ℝ → PhasePoint) (p : ℝ) :=
  {t ∈ J | difference X Y t ≤ p}

lemma kernel (hb : 0 < b) (hw : 0 < W) (hd : 0 < δ) (cl : IsClosed J)
    (cx : ContinuousOn X J) (cy : ContinuousOn Y J)
    (close : ∀ p, δ ≤ p → volume (Small J X Y p) ≤ ENNReal.ofReal (W*p)) :
    peak J b δ X Y ≤ ENNReal.ofReal (4*W/b) := by
  let c (n : ℕ) := (2:ℝ)^n*δ
  have pc (n) : 0 < c n := by unfold c; positivity
  let A (n : ℕ) := Small J X Y (2*c n)
  let f (n : ℕ) := (A n).indicator (fun _ => ENNReal.ofReal ((c n ^ 2)⁻¹))
  have ma (n : ℕ) : MeasurableSet (A n) :=
    (cl.isClosed_le (cx.fst.sub cy.fst).norm continuousOn_const).measurableSet
  have mf (n : ℕ) : Measurable (f n) := measurable_const.indicator (ma n)
  have bnd (n : ℕ) :
      (∫⁻ t, f n t) ≤ ENNReal.ofReal (2*W/δ) * ((2:ℝ≥0∞)⁻¹)^n := by
    have l : δ ≤ c n := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    have w : δ ≤ 2*c n := by linarith
    have h := pc n
    rw [show ((2:ℝ≥0∞)⁻¹)^n = ENNReal.ofReal (((2:ℝ)⁻¹)^n) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num]
    unfold f
    rw [lintegral_indicator_const (ma _)]
    refine (mul_le_mul' le_rfl (close _ w)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_pow]
    unfold c
    field_simp
  unfold peak BTest
  rw [←lintegral_indicator cl.measurableSet]
  have dom : J.indicator (BIntegrand δ (fun t => (X t).1) (fun t => (Y t).1)) ≤
      fun t => ∑' n, f n t := by
    intro t
    by_cases m : t ∈ J
    · obtain ⟨n,lo,hi⟩ := exists_nat_pow_near
        ((one_le_div hd).mpr (le_add_of_nonneg_right (differ_nn X Y t))) (by norm_num : (1:ℝ)<2)
      rw [le_div_iff₀ hd] at lo
      rw [div_lt_iff₀ hd,pow_succ] at hi
      have a : t ∈ A n := ⟨m,by unfold c; linarith⟩
      refine le_trans ?_ (le_tsum (fun n => f n t) n)
      rw [indicator_of_mem m]
      unfold f
      rw [indicator_of_mem a]
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos (pc _) _) (pow_le_pow_left₀ (pc _).le lo 2))
    rw [indicator_of_notMem m]
    exact bot_le
  refine (mul_le_mul' le_rfl (lintegral_mono dom)).trans ?_
  rw [lintegral_tsum (fun n => (mf n).aemeasurable)]
  refine (mul_le_mul' le_rfl (tsum_le_tsum bnd)).trans_eq ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv,
    ←show ENNReal.ofReal 2 = 2 by norm_num,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

end
end NewtonI.TwoChords.Residence
