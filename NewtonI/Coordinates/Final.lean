import NewtonI.Coordinates.Missing

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph Sync Reduction.Blocks PinMoment
variable {T : Twin P Q} {Y X δ σ ρ r : ℝ} {H : Full A.n}
  {D : Orbit.Path (P.commonTime Q) (Op (CoulombR3.Section2.Particles.State A.n))}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z S₀ : Finset (Sym2 H.verts)}
variable {p : LocalTestParams} {C β μ γ η m : ℝ}

def Thin (L : Layout H.verts) (T : Twin P Q) (E : Finset (Sym2 H.verts)) (μ : ℝ) :=
  ∀ i j : H.verts, s(i,j) ∈ E → i ≠ j ∧ ∃ s, L.Link i j s ∧
    (∫ t in P.commonSet Q, |t-s| * T.K s(i.val,j.val) t) ≤ μ

lemma thin_cost (fit : L.Fits (P.commonTime Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    (dyn : Dynamic D) (y : L.Bound T.ha D Y) (h : Thin L T E μ) :
    L.Cost T.ha D (T.pile E) 0 (E.card*(4*μ)) Y := by
  have v : ∀ e ∈ E, L.Cost T.ha D (T.term e) 0 (4*μ) Y := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨ne,s,link,m⟩ := h i j he
      rw [T.term_mk]
      exact link.bill fit reg dyn y (T.dominates _ _ (fun q => ne (Subtype.ext q))) m
  simpa only [Finset.sum_const,Finset.sum_const_zero,nsmul_eq_mul,mul_zero,Twin.pile] using
    Layout.Cost.sum E T.term (fun _ => 0) (fun _ => 4*μ) v

def lastFee (m C δ ρ β μ η : ℝ) := m * (2*tariff C δ ρ β + 4*μ) + η + ρ

structure Costs (T : Twin P Q) (L : Layout H.verts) (p : LocalTestParams)
    (S₀ J E : Finset (Sym2 H.verts)) (m C δ ρ β μ η : ℝ) : Prop where
  c : 0 ≤ C
  d : 0 ≤ δ
  f : 0 ≤ ρ
  b : 0 ≤ β
  b' : 0 ≤ μ
  dis : Disjoint S₀ J
  all : S₀ ∪ J = edges H.coe
  count : (J.card:ℝ) ≤ m
  sub : E ⊆ J
  exclusive : Exclusive E
  weak : Thin L T (J \ E) μ
  sparse : 4 * (∑ e ∈ holes H, edgeMass T H e) ≤ η
  strong : ∀ r : ℝ, |r| ≤ 1 →
    let U := J ∪ holes H
    let X := lastStage T S₀ U r
    (L.matrix T.ha X).det ≠ 0 → ∀ y : ℝ, L.Bound T.ha X y →
    L.Cost T.ha X (T.feedback H.verts) 0 ρ y →
    ∀ i j : H.verts, s(i,j) ∈ E → ∃ s, Pinned L T p S₀ U i j s r δ ρ y ∧ Near T p i j s C β

lemma Costs.bill (z : Costs T L p S₀ J E m C δ ρ β μ η)
    (fit : L.Fits (P.commonTime Q)) (fb : Control H T ρ) (hr : |r| ≤ 1)
    (reg : (L.matrix T.ha (lastStage T S₀ (J ∪ holes H) r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S₀ (J ∪ holes H) r) Y) :
    L.Cost T.ha (lastStage T S₀ (J ∪ holes H) r) (lastForce T (J ∪ holes H))
      (flat C) (lastFee m C δ ρ β μ η) Y := by
  have f := fb.bill ((external_base T S₀).stage (lastForce T (J ∪ holes H)) r) y
  have a := matching_bill hr y z.c z.d z.f z.exclusive (z.strong r hr reg Y y f)
  have b := thin_cost fit reg (last_dynamic T S₀ (J ∪ holes H) r) y z.weak
  have c := holes_bill y z.sparse
  have j : J ⊆ edges H.coe := by rw [← z.all]; exact Finset.subset_union_right
  have j0 : Disjoint E (J \ E) := Finset.disjoint_sdiff
  have eq : T.pile J = T.pile E + T.pile (J \ E) := by
    rw [← T.pile_union _ _ j0,Finset.union_sdiff_of_subset z.sub]
  rw [lastForce,T.pile_union _ _ (holes_out j),eq]
  refine (((a.add b).add c).add f).mono (by simp) ?_ y.1
  have em : (E.card:ℝ) ≤ m := (Nat.cast_le.mpr (Finset.card_le_card z.sub)).trans z.count
  have jm : ((J \ E).card:ℝ) ≤ m :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans z.count
  have pc := z.c
  have pd := z.d
  have pf := z.f
  have pb := z.b
  have pm := z.b'
  rw [lastFee,mul_add]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right em (by unfold tariff rem; positivity))
    (mul_le_mul_of_nonneg_right jm (by positivity))) le_rfl) le_rfl

theorem install (z : Costs T L p S₀ J E m C δ ρ β μ η)
    (fit : L.Fits (P.commonTime Q)) (fb : Control H T ρ)
    (ro : Room Y X (flat C) (lastFee m C δ ρ β μ η) γ)
    (old : L.Bound T.ha (T.base S₀) Y) (reg : (L.matrix T.ha (T.base S₀)).det ≠ 0) :
    (L.matrix T.ha T.whole).det ≠ 0 ∧ L.Bound T.ha T.whole X ∧
    Real.exp (-γ)*|(L.matrix T.ha (T.base S₀)).det| ≤ |(L.matrix T.ha T.whole).det| := by
  have e := last_eq T z.dis z.all
  rw [lastStage,CoulombR3.Section3.Coordinates.stage,one_smul] at e
  rw [← e]
  exact ro.use fit old reg (last_acc T (J ∪ holes H)) (fun r hr ok Y y =>
    z.bill fit fb (by rw [abs_of_nonneg hr.1]; exact hr.2) ok y)

theorem install_det (z : Costs T L p S₀ J E m C δ ρ β μ η)
    (fit : L.Fits (P.commonTime Q)) (fb : Control H T ρ)
    (ro : Room Y X (flat C) (lastFee m C δ ρ β μ η) γ)
    (old : Ordered T H.verts L S₀ Y σ) (small : γ + σ ≤ Real.log 2) :
    1/2 ≤ |(L.matrix T.ha T.whole).det| := by
  have a := (install z fit fb ro old.1 old.reg).2.2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left old.2 (Real.exp_pos _).le).trans a)
  rw [← Real.exp_add,← neg_add]
  exact (show (1:ℝ)/2 = Real.exp (-Real.log 2) by
    rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]).trans_le
    (Real.exp_le_exp.mpr (neg_le_neg small))

end
end NewtonI.Coordinates
