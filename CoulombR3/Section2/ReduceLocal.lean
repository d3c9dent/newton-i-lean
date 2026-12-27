import CoulombR3.Section2.ReduceMove
import CoulombR3.Section2.SyncEndpoint
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open MeasureTheory CoulombR3.Section1
set_option maxHeartbeats 1500000
variable {n : ℕ} {P : GroupSystem n}
def mass (T t A : ℝ) (e : LocalEdge P) := (e.omega T t A).real univ

theorem floor_mass {B : VlasovBackground} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B n Ω} {ω : Ω} {s : ℝ}
    (hP : IsPhysicalSystem B S ω s P)
    (state : ∀ i, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    {t A : ℝ} (ht : 0 < t) (ha : 0 < A) (hn : 3 ≤ P.N)
    (log : A*(2*B.C0+1)^2*Real.log P.N ≤ P.N^(1/5:ℝ)) (e : LocalEdge P) :
    P.N^(-(6/5:ℝ)) ≤ mass B.T t A e := by
  have np := P.hN
  have lp := log_pos_of_three_le hn
  have h0 := hP.2.2.1
  have z : 0 ≤ P.t₁ := h0 ▸ P.ht
  have sep (u : ℝ) (hu : u ∈ Icc 0 P.t₁) : 0 < P.r e.left e.right u :=
    P.hsep _ _ e.property.2.1 e.property.2.2 u (by simpa only [h0] using hu)
  have x := hP.2.2.2.2.2.2.2.2.2.2.2.1
  have r := sep 0 ⟨le_rfl,z⟩
  have b (i) : ‖P.x i 0‖ ≤ B.C0 := by rw [x]; linarith [state i,norm_nonneg (S.Z i ω).2]
  have ru : P.r e.left e.right 0 ≤ 2*B.C0+1 := by
    unfold GroupSystem.r
    linarith [norm_sub_le (P.x e.left 0) (P.x e.right 0),b e.left,b e.right]
  have q := P.qScale_pos_of_r_pos r
  have q1 : P.qScale e.left e.right 0 ≤ 1 := min_le_left ..
  have ds := Sync.dstar_le e h0 B.hT ht ha hn (hP.2.2.2.1 ▸ hP.2.1)
  rw [LocalEdge.dStar,P.pulseDStarMeasure_real_univ _ _ h0 sep ht] at ds
  apply le_of_mul_le_mul_left _ (show 0 < A*Real.log P.N by positivity)
  refine le_trans ?_ ds
  apply le_add_of_le_of_nonneg _ (mul_nonneg (inv_nonneg.mpr np.le)
    (integral_nonneg fun x => inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)))
  rw [← one_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ A*Real.log P.N * P.N^(-(6/5:ℝ)) * (P.N*(2*B.C0+1)^2*1) := by
      gcongr
      all_goals first | positivity | linarith
    _ = (A*(2*B.C0+1)^2*Real.log P.N)*P.N^(-(6/5:ℝ))*P.N := by ring
    _ ≤ P.N^(1/5:ℝ)*P.N^(-(6/5:ℝ))*P.N := by gcongr
    _ = 1 := by rw [← Real.rpow_add np]; norm_num; rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ np.ne'

def LocalHit (p : LocalTestParams) (T t A : ℝ) (e f : LocalEdge P) :=
  (∃ l, P.N^p.lam ≤ (e.omega T t A).real (e.scaleWindow l)) ∨
  (∃ l, P.N^(-p.a) ≤ (e.dStar t).real (e.scaleWindow l) ∧
    P.N^(1-p.rho)*LocalEdge.dyadicScale l ^ 2 ≤ mass T t A f) ∨
  P.N^(1-3*p.sigma) ≤ mass T t A f ∨ P.N^p.lamStar ≤ mass T t A f ∨
  (∃ a b, P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale ∧
    P.N^(1-4*p.chi)*e.initialScale^2 ≤ (e.omega T t A).real (Icc a b))

lemma large_edge (p : LocalTestParams) {T t A : ℝ} (e f : LocalEdge P)
    (h0 : P.t₀ = 0) (hT : 0 < T) (ht : 0 < t) (ha : 0 < A) (hn : 3 ≤ P.N)
    (q : ∀ u ∈ Icc 0 P.t₁, P.N ^ (-(1/3:ℝ)) ≤ P.qScale e.left e.right u)
    (occ : LocalHit p T t A e f) : 1 ≤ mass T t A e ∨ 1 ≤ mass T t A f := by
  have np := P.hN
  have one : 1 ≤ P.N := by linarith
  have l := p.hlam_lt
  norm_num at l
  letI := (Sync.omega_law e h0 hT ht ha hn).finite
  have aux (x y z : ℝ) (h : 0 ≤ x+2*y) (hz : P.N^y ≤ z) : 1 ≤ P.N^x*z^2 := by
    have hh := Real.one_le_rpow one h
    rw [Real.rpow_add np,mul_comm (2:ℝ),Real.rpow_mul np.le,Real.rpow_two] at hh
    exact hh.trans (by gcongr)
  rcases occ with ⟨i,h⟩|⟨i,h,k⟩|h|h|⟨a,b,u,v⟩
  · exact .inl ((Real.one_le_rpow one p.hlam_pos.le).trans (h.trans (measureReal_mono (subset_univ _))))
  · have ne : (e.scaleWindow i).Nonempty := by
      by_contra! he
      rw [he,measureReal_empty] at h
      exact (Real.rpow_pos_of_pos np _).not_ge h
    obtain ⟨x,hx⟩ := ne
    have z : 0 ≤ P.t₁ := h0 ▸ P.ht
    exact .inr ((aux _ (-(1/3:ℝ)) _ (by unfold LocalTestParams.rho LocalTestParams.sigma; linarith)
      ((q _ ⟨le_min z (le_max_right x 0),min_le_left ..⟩).trans hx.2)).trans k)
  · exact .inr ((Real.one_le_rpow one (by unfold LocalTestParams.sigma; linarith)).trans h)
  · exact .inr ((Real.one_le_rpow one (by linarith [p.hlam_pos,p.hlamStar_lo])).trans h)
  · exact .inl ((aux _ _ _ (by unfold LocalTestParams.chi; linarith [p.hnu_pos]) u).trans
      (v.trans (measureReal_mono (subset_univ _))))

lemma pair_loss {N : ℝ} (hn : 1 < N) (w : Sym2 V → ℝ) (e f : Sym2 V)
    (he : N^(-(6/5:ℝ)) ≤ w e) (hf : N^(-(6/5:ℝ)) ≤ w f)
    (big : 1 ≤ w e ∨ 1 ≤ w f) (two : edges J = {e,f}) : loss N w J ≤ 6/5 := by
  have h : ((edges J).filter fun x => w x < 1).card ≤ 1 := by
    rw [two]
    rcases big with h|h
    · exact le_trans (Finset.card_le_card (show _ ⊆ ({f} : Finset _) from by
        intro i hi; simp at hi ⊢; grind)) (by simp)
    · exact le_trans (Finset.card_le_card (show _ ⊆ ({e} : Finset _) from by
        intro i hi; simp at hi ⊢; grind)) (by simp)
  have u := sparse_loss hn (by norm_num : (0:ℝ) ≤ 6/5) (edges J) (w:=w)
    (fun i hi => by rw [two] at hi; simp at hi; grind) h
  simpa [loss] using u

theorem physical_loss {B : VlasovBackground} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B n Ω} {ω : Ω} {s : ℝ}
    (hP : IsPhysicalSystem B S ω s P)
    (state : ∀ i, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    {t A β : ℝ} (ht : 0 < t) (ha : 0 < A) (hn : 3 ≤ n)
    (log : A*(2*B.C0+1)^2*Real.log P.N ≤ P.N^(1/5:ℝ))
    {D : SimpleGraph (Fin n)}
    (groups : ∀ U : Finset (Fin n), IsUnionOfOneOrTwoStrongComponents D U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (p : LocalTestParams) (e f : LocalEdge P) (hit : LocalHit p B.T t A e f)
    (w : Sym2 (Fin n) → ℝ)
    (weights : ∀ i : LocalEdge P, w s(i.left,i.right) = mass B.T t A i)
    {H : SimpleGraph (Fin n)} (J : H.Subgraph)
    (two : edges J = {s(e.left,e.right),s(f.left,f.right)}) : loss P.N w J ≤ 6/5 := by
  have n3 : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hn
  have low := floor_mass hP state ht ha n3 log
  have big := large_edge p e f hP.2.2.1 B.hT ht ha n3 (fun u hu =>
    (localPair_trace_of_bulk hP hn ha groups e.property.2.2 hu).1) hit
  exact pair_loss (J:=J) (by linarith : 1 < P.N) w s(e.left,e.right) s(f.left,f.right) (by rw [weights]; exact low e)
    (by rw [weights]; exact low f) (by rw [weights,weights]; exact big) (by rw [two]; ext; simp)

end
end CoulombR3.Section2.Reduction


