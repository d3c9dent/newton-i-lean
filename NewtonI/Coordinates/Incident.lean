import NewtonI.Coordinates.Feedback
import CoulombR3.Section3.CoordinatesPiece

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

open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

lemma K_nonneg (T : Twin P Q) (e : Sym2 (Fin A.n)) (_ht : t ∈ P.commonSet Q) :
    0 ≤ T.K e t := P.bare_nn Q e t

lemma K_cont (T : Twin P Q) (e : Sym2 (Fin A.n)) :
    ContinuousOn (T.K e) (P.commonSet Q) := P.bare_cont Q e

def neighbors (T : Twin P Q) (e : Sym2 (Fin A.n)) (t : ℝ) := ∑ j ∈ touching e, T.K j t

lemma neighbors_nn (T : Twin P Q) (e : Sym2 (Fin A.n)) (ht : t ∈ P.commonSet Q) :
    0 ≤ neighbors T e t := Finset.sum_nonneg fun _ _ => K_nonneg T _ ht

lemma neighbors_cont (T : Twin P Q) (e : Sym2 (Fin A.n)) :
    ContinuousOn (neighbors T e) (P.commonSet Q) :=
  continuousOn_finsetSum _ (fun j _ => K_cont T j)

lemma neighbors_integral (T : Twin P Q) (e : Sym2 (Fin A.n)) {W : Set ℝ} (h : W ⊆ P.commonSet Q) :
    (∫ t in W, neighbors T e t) = ∑ i ∈ touching e, (∫ t in W, T.K i t) :=
  integral_finsetSum _ fun j _ => (K_cont T j).integrableOn_Icc.mono_set h

lemma incident {I : Type} (T : Twin P Q) (ht : t ∈ P.commonSet Q) {a b : Fin A.n} (ne : a ≠ b)
    (U : Finset I) (f : I → Fin A.n) (inj : Injective f) (k : I → R3)
    (y : 0 ≤ Y)
    (ok : ∀ m ∈ U, k m ≠ 0 →
      a ≠ f m ∧ b ≠ f m ∧ ‖k m‖ ≤ Y * T.K s(a,f m) t) :
    ‖∑ m ∈ U, k m‖ ≤ Y * neighbors T s(a,b) t := by
  let A := U.filter (fun m => k m ≠ 0)
  let g := fun m => s(a,f m)
  have sub : A.image g ⊆ touching s(a,b) := by
    intro e he
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a',b',_⟩ := ok m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,a,f m,ne.symm,a',Sym2.eq_swap,rfl,?_⟩
    intro e; rcases Sym2.eq_iff.mp e with eq|eq <;> grind
  have mono : InjOn g A := by
    intro i _ j _ e; apply inj
    rcases Sym2.eq_iff.mp e with h|h <;> grind
  have keep : (∑ m ∈ A, k m) = ∑ m ∈ U, k m := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro m h n
    exact Classical.byContradiction fun e => n (Finset.mem_filter.mpr ⟨h,e⟩)
  rw [← keep,neighbors,Finset.mul_sum]
  apply (norm_sum_le ..).trans
  have v := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => Y * T.K e t) sub
    (fun i _ _ => mul_nonneg y (K_nonneg T _ ht))
  rw [Finset.sum_image mono] at v
  exact (Finset.sum_le_sum (fun m h => (ok m (Finset.mem_filter.mp h).1
    (Finset.mem_filter.mp h).2).2.2)).trans v

open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State A.n} {v : Seg (P.commonTime Q)}

lemma each (T : Twin P Q) {a b : Fin A.n} (ne : a ≠ b) (w : R3) {c : ℝ} (h : ‖w‖ ≤ c) :
    ‖T.block a b v w‖ ≤ c*T.K s(a,b) v := by
  rw [mul_comm]
  exact ((T.block a b v).le_of_opNorm_le ((T.dominates _ _ ne).2 v) _).trans
    (mul_le_mul_of_nonneg_left h (K_nonneg T _ v.property))

lemma wall_bound (T : Twin P Q) (ne : i ≠ j) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l z‖ ≤ Y) :
    ‖T.wall V i v z‖ ≤ Y * neighbors T s(i.val,j.val) v := by
  rw [T.wall_val]
  apply incident T v.property (fun e => ne (Subtype.ext e)) _ id injective_id _ y
  intro k hk _
  have r := (Finset.mem_filter.mp hk).2
  have n (l : V) : l.val ≠ k := fun e => r (e ▸ l.property)
  exact ⟨n _,n _,each T (n _) _ (w i)⟩

lemma norm_difference (w : ∀ l : V, ‖pos l z‖ ≤ Y) (i l : V) : ‖CoulombR3.Section2.Particles.diff z i l‖ ≤ 2*Y := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (w i) (w l))

lemma mate_term (T : Twin P Q) (w : ∀ l : V, ‖pos l z‖ ≤ Y)
    (no : s(i,j) ∉ S) (l : V)
    (e : (if s(i,l) ∈ S then T.block i l v (CoulombR3.Section2.Particles.diff z i l) else 0) ≠ 0) :
    i.val ≠ l.val ∧ j.val ≠ l.val ∧
      ‖if s(i,l) ∈ S then T.block i l v (CoulombR3.Section2.Particles.diff z i l) else 0‖ ≤ 2*Y*T.K s(i.val,l.val) v := by
  have m : s(i,l) ∈ S := by by_contra h; exact e (ite_eq_right h)
  rw [ite_eq_left m] at e ⊢
  have n : i.val ≠ l.val := by
    intro b
    have q := sub_eq_zero.mpr (congrArg (fun u => (z u).1) b)
    exact e ((congrArg (T.block i l v) q).trans (map_zero _))
  have f : j.val ≠ l.val := by
    intro b
    apply no
    rwa [show j = l from Subtype.ext b]
  exact ⟨n,f,each T (v:=v) n _ (norm_difference w i l)⟩

lemma pile_bound (T : Twin P Q) (ne : i ≠ j) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l z‖ ≤ Y)
    (no : s(i,j) ∉ S) : ‖T.pile S i v z‖ ≤ 2*Y * neighbors T s(i.val,j.val) v := by
  rw [T.pile_val]
  refine incident T v.property (a:=i.val) (b:=j.val) (fun e => ne (Subtype.ext e)) Finset.univ
    (Subtype.val : V → Fin A.n) Subtype.val_injective
    (fun l => if s(i,l) ∈ S then T.block i l v (CoulombR3.Section2.Particles.diff z i l) else 0) (Y:=2*Y) (by positivity) ?_
  exact fun l _ => mate_term T w no l

def lastForce (T : Twin P Q) (U : Finset (Sym2 V)) := T.pile U + T.feedback V
def lastStage (T : Twin P Q) (S U : Finset (Sym2 V)) (r : ℝ) :=
  stage (T.base S) (boost (lastForce T U)) r

lemma last_acc (T : Twin P Q) (U : Finset (Sym2 V)) : Accelerations (lastForce T U) :=
  (T.pile_acc U).plus (T.feedback_acc V)

lemma last_dynamic (T : Twin P Q) (S U : Finset (Sym2 V)) (r : ℝ) :
    Dynamic (lastStage T S U r) := (T.base_dynamic S).stage _ _

lemma last_val (T : Twin P Q) (i : V) (z : State A.n) :
    vel i (lastStage T S U r v z) = T.wall V i v z + T.pile S i v z +
      r • (T.pile U i v z + T.feedback V i v z) := by
  change ((T.base S v z + r • (boost (lastForce T U) v z)) i).2 = _
  rw [Pi.add_apply,Pi.smul_apply,T.base_val,boost_on]; rfl

lemma last_row (T : Twin P Q) (ne : i ≠ j) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l z‖ ≤ Y)
    (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U) (hr : |r| ≤ 1) :
    ‖vel i (lastStage T S U r v z) - r • T.block i j v (CoulombR3.Section2.Particles.diff z i j)‖ ≤
      5*Y * neighbors T s(i.val,j.val) v + ‖T.feedback V i v z‖ := by
  have f : T.pile U = T.term s(i,j) + T.pile (U.erase s(i,j)) :=
    (Finset.add_sum_erase U (fun e => T.term e) yes).symm
  rw [last_val,f,Pi.add_apply,add_apply,add_apply,T.term_left,add_assoc
    (T.block i j v (CoulombR3.Section2.Particles.diff z i j)),smul_add,add_left_comm,add_sub_cancel_left]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  have p := pile_bound T ne y w (v:=v) (Finset.notMem_erase s(i,j) U)
  have l := (norm_add_le ..).trans (add_le_add (wall_bound T ne y w (v:=v)) (pile_bound T ne y w no (v:=v)))
  exact (add_le_add l ((mul_le_of_le_one_left (norm_nonneg _) hr).trans
    ((norm_add_le ..).trans (add_le_add_left p _)))).trans_eq (by ring)

open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State A.n} {v : Seg (P.commonTime Q)}

def relative (i j : Fin A.n) := vel i - vel j

def coupled (T : Twin P Q) (i j : Fin A.n) (r t : ℝ) : State A.n →L[ℝ] R3 :=
  (2*r) • ((curve T.ha (T.block i j) t).comp (sep i j))

def other (T : Twin P Q) (S U : Finset (Sym2 V)) (i j : V) (r t : ℝ) : State A.n →L[ℝ] R3 :=
  (relative i j).comp (curve T.ha (lastStage T S U r) t) - coupled T i j r t

lemma coupled_cont (T : Twin P Q) (i j : Fin A.n) (r : ℝ) : Continuous (coupled T i j r) :=
  (continuous_const (y:=2*r)).smul ((cont_curve T.ha (T.block i j)).clm_comp (continuous_const (y:=sep i j)))

lemma other_cont (T : Twin P Q) (S U : Finset (Sym2 V)) (i j : V) (r : ℝ) :
    Continuous (other T S U i j r) :=
  (continuous_const.clm_comp (cont_curve T.ha (lastStage T S U r))).sub (coupled_cont ..)

lemma coupled_bound (T : Twin P Q) (ne : i ≠ j) (hr : |r| ≤ 1) (ht : t ∈ P.commonSet Q)
    (z : State A.n) :
    ‖coupled T i j r t z‖ ≤ 2*T.K s(i.val,j.val) t * ‖sep i j z‖ := by
  rw [coupled,smul_apply,ContinuousLinearMap.comp_apply,norm_smul,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),at_curve T.ha _ ht,mul_assoc 2 (T.K _ _)]
  apply mul_le_mul (mul_le_of_le_one_right (by norm_num) hr) _ (norm_nonneg _) (by norm_num)
  exact (T.block i j ⟨t,ht⟩).le_of_opNorm_le
    ((T.dominates _ _ (fun e => ne (Subtype.ext e))).2 _) _

variable {z' : ℝ → State A.n}
lemma other_bound (T : Twin P Q) (ne : i ≠ j) (hr : |r| ≤ 1)
    (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (ht : t ∈ P.commonSet Q) (y : 0 ≤ Y) (w : ∀ l : V, ‖pos l (z' t)‖ ≤ Y) :
    ‖other T S U i j r t (z' t)‖ ≤
      10*Y * neighbors T s(i.val,j.val) t + 2*mass T.ha (T.feedback V) z' t := by
  let v : Seg (P.commonTime Q) := ⟨t,ht⟩
  let b (l k : V) := vel l (lastStage T S U r v (z' t)) -
    r • T.block l k v (CoulombR3.Section2.Particles.diff (z' t) l k)
  have eq : other T S U i j r t (z' t) = b i j - b j i := by
    simp only [b,other,relative,sub_apply,ContinuousLinearMap.comp_apply,coupled,smul_apply,
      sep_val,at_curve T.ha _ ht]
    rw [T.block_symm j i,show CoulombR3.Section2.Particles.diff (z' t) j i = -CoulombR3.Section2.Particles.diff (z' t) i j from (neg_sub ..).symm,map_neg,
      smul_neg,two_mul,add_smul]
    unfold v; abel
  have m (l : V) : ‖T.feedback V l v (z' t)‖ ≤ mass T.ha (T.feedback V) z' t := by
    rw [mass]
    have a := Finset.single_le_sum (f:=fun k => ‖curve T.ha (T.feedback V k) t (z' t)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
    rw [at_curve T.ha _ ht] at a
    exact a
  have a := last_row T ne y w no yes hr (v:=v)
  have b := last_row T ne.symm y w (S:=S) (U:=U)
    (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap]) hr (v:=v)
  rw [show s(j.val,i.val) = s(i.val,j.val) from Sym2.eq_swap] at b
  rw [eq]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (a.trans (add_le_add_right (m i) _))
    (b.trans (add_le_add_right (m j) _))).trans_eq (by simp only [v]; ring)

open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State A.n} {v : Seg (P.commonTime Q)}

variable {W : Set ℝ} {Z : ℝ → State A.n} {q : ℝ}

lemma other_cost (ne : i ≠ j) (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (mw : MeasurableSet W) (sub : W ⊆ P.commonSet Q) (sub' : uIcc s q ⊆ W)
    (y : 0 ≤ Y) (w : ∀ v ∈ P.commonSet Q, ∀ l : V, ‖pos l (Z v)‖ ≤ Y)
    (iz : IntegrableOn Z (P.commonSet Q))
    (adj : (∫ v in W, neighbors T s(i.val,j.val) v) ≤ δ)
    (fb : (∫ v in P.commonSet Q, mass T.ha (T.feedback V) Z v) ≤ ρ*Y) :
    ‖∫ v in s..q, other T S U i j r v (Z v)‖ ≤ (10*δ+2*ρ)*Y := by
  have m := mass_int T.ha (T.feedback V) iz
  have k := (neighbors_cont T s(i.val,j.val)).integrableOn_Icc (μ:=volume)
  have a := (k.mono_set sub).const_mul (10*Y)
  have b := (m.mono_set sub).const_mul 2
  have l := (on_apply (other_cont T S U i j r).continuousOn iz).mono_set sub
  have h := cost_on sub' mw l (a.add b)
    (fun v hv => other_bound T ne hr no yes (sub hv) y (w _ (sub hv)))
  apply h.trans
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_const_mul,integral_const_mul]
  have f := (setIntegral_mono_set m (Eventually.of_forall (fun _ => Finset.sum_nonneg
    (fun _ _ => norm_nonneg _))) (Eventually.of_forall sub)).trans fb
  exact (add_le_add (mul_le_mul_of_nonneg_left adj (by positivity))
    (mul_le_mul_of_nonneg_left f (by norm_num))).trans_eq (by ring)

def hit (i j l : V) (s t u : ℝ) : ℝ :=
  if (l = i ∨ l = j) ∧ between s t u then 1 else 0

lemma hit_nn (i j l : V) (s t u : ℝ) : 0 ≤ hit i j l s t u := by
  unfold hit; split <;> norm_num

lemma hit_diag (i j l : V) (s t : ℝ) : hit i j l s t t = 0 := by
  unfold hit between
  split_ifs <;> simp_all [min_def,max_def]; split_ifs at * <;> grind

lemma hit_bound (ne : i ≠ j) (l : V) (hx : ‖x‖ ≤ 1) (hs : u ≠ s)
    (hq : q = s ∨ between s t q) :
    ‖relative i j (impulse (fire l x) q u - impulse (fire l x) s u)‖ ≤ hit i j l s t u := by
  have e : ‖relative i j (fire l x)‖ ≤ 1 := by
    change ‖(fire l x i).2 - (fire l x j).2‖ ≤ 1
    have f : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    rw [fire_apply,fire_apply]
    split_ifs <;> simp_all
  by_cases a : l = i ∨ l = j
  · unfold hit impulse between at *
    split_ifs <;> simp_all <;> grind
  push Not at a
  have eq : relative i j (fire l x) = 0 := by
    change (fire l x i).2 - (fire l x j).2 = _
    rw [fire_apply,fire_apply,ite_eq_right (show i.val ≠ l.val from fun v => a.1 (Subtype.ext v.symm)),
      ite_eq_right (show j.val ≠ l.val from fun v => a.2 (Subtype.ext v.symm))]
    exact sub_self _
  unfold impulse;split <;> split <;> simp [eq,hit,a]

open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State A.n} {v : Seg (P.commonTime Q)}

variable {W : Set ℝ} {Z : ℝ → State A.n} {q : ℝ}

lemma relative_position (d : Dynamic D) (hu : L.off (P.commonTime Q) u) (i j l : V) (x : R3)
    (hs : s ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) :
    sep i j (L.column T.ha D u l x t) - sep i j (L.column T.ha D u l x s) =
      ∫ v in s..t, relative i j (L.column T.ha D u l x v) := by
  have iz : IntegrableOn (L.column T.ha D u l x) (P.commonSet Q) :=
    L.green_int_time T.ha D u (fire l x)
  have w (p : V) : IntegrableOn (fun v => vel p.val (L.column T.ha D u l x v)) (uIcc s t) volume :=
    (vel p.val).integrable_comp (iz.mono_set (uIcc_subset_Icc hs ht))
  simp only [sep,relative,sub_apply]
  rw [sub_sub_sub_comm,Layout.velocity_law d hu T.ha l x i hs ht,
    Layout.velocity_law d hu T.ha l x j hs ht,
    intervalIntegral.integral_sub (w i).intervalIntegrable (w j).intervalIntegrable]

lemma Layout.Link.miss (h : L.Link i j s) (hu : L.off a u) : u ≠ s := by
  rintro rfl
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact hu.2 ⟨i,rfl⟩
  · exact hu.2 ⟨j,rfl⟩

lemma velocity_split (T : Twin P Q) (S U : Finset (Sym2 V)) (r : ℝ)
    (hu : L.off (P.commonTime Q) u) (i j l : V) (x : R3)
    (hs : s ∈ P.commonSet Q) (hq : q ∈ P.commonSet Q) :
    let z := L.column T.ha (lastStage T S U r) u l x
    relative i j (z q) - relative i j (z s) - (∫ v in s..q, coupled T i j r v (z v)) =
      relative i j (impulse (fire l x) q u - impulse (fire l x) s u) +
      ∫ v in s..q, other T S U i j r v (z v) := by
  intro z
  let D := lastStage T S U r
  have iz : IntegrableOn z (P.commonSet Q) := L.green_int_time T.ha D u (fire l x)
  have a := (on_apply (coupled_cont T i j r).continuousOn iz).mono_set (uIcc_subset_Icc hs hq)
  have b := (on_apply (other_cont T S U i j r).continuousOn iz).mono_set (uIcc_subset_Icc hs hq)
  rw [← map_sub,L.law T.ha D (Ioo_subset_Icc_self hu.1) l x hs hq,map_add,
    ← (relative i j).intervalIntegral_comp_comm (L.part T.ha D u l x hs hq)]
  have eq (v) : relative i j (curve T.ha D v (z v)) =
      coupled T i j r v (z v) + other T S U i j r v (z v) := by
    unfold other
    rw [sub_apply,add_sub_cancel]; rfl
  change _ + (∫ v in s..q, relative i j (curve T.ha D v (z v))) - _ = _
  simp_rw [eq]
  rw [intervalIntegral.integral_add a.intervalIntegrable b.intervalIntegrable]
  abel

open Sync PinMoment Reduction.Blocks
variable {P Q : Trial A} {T : Twin P Q} {V : Set (Fin A.n)}
    {L : Layout V} {D : Orbit.Path (P.commonTime Q) (Op (State A.n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State A.n} {v : Seg (P.commonTime Q)}

variable {β : ℝ}


end
end NewtonI.Coordinates
