import NewtonI.Net.Occupied

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

namespace Point
open Binary Tube
variable {A : Cover.Family} {n p : ℕ} {β u t b L E H M C : ℝ} {x y : Point A}

def cost (β C : ℝ) := max (exponent (bulkK0 β) C+2) 97 + 1

lemma tolerance_pos (a : Ready A β) : 0 < tolerance A.n β := Real.rpow_pos_of_pos a.pos _

lemma all_points (h : Uniform (bulkK0 β) L M E C) (a : Ready A β)
    (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E)
    (hu : u ∈ A.I) (hβ : 0 < β) (hb : β ≤ 1/10) :
    Covered (fun x : Point A => Window β u x.R) ((A.n:ℝ)^cost β C)
      (near u ((C+4)*tolerance A.n β)) := by
  let r := near (A:=A) u ((C+4)*tolerance A.n β)
  have h₁ := clean_cover h a hL hM hE hu hβ
  have h₂ := paired_cover a hβ hb hu
  have hc : Covered (Clean (A:=A) β u) ((A.n:ℝ)^(exponent (bulkK0 β) C + 2)) r :=
    h₁.mono le_rfl (fun _ _ _ _ h => h.mono (mul_le_mul_of_nonneg_right (by linarith)
      (tolerance_pos a).le))
  have hp : Covered (Paired (A:=A) β u) ((A.n:ℝ)^97) r :=
    h₂.mono le_rfl (fun _ _ _ _ he => he.mono (mul_le_mul_of_nonneg_right (by linarith [h.large])
      (tolerance_pos a).le))
  have hu' := hc.union hp
  have he : (fun x : Point A => Clean β u x ∨ Paired β u x) = (fun x => Window β u x.R) := by
    funext x; apply propext
    unfold Clean Paired; tauto
  rw [he] at hu'
  apply hu'.enlarge
  let D := max (exponent (bulkK0 β) C+2) 97
  have hd : 0 ≤ (A.n:ℝ)^D := Real.rpow_nonneg a.pos.le _
  rw [cost,Real.rpow_add_one a.pos.ne']
  have h₃ : (A.n:ℝ)^97 ≤ (A.n:ℝ)^D := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le a.one (by norm_num; exact le_max_right _ _)
  linarith only [h₃,Real.rpow_le_rpow_of_exponent_le a.one
    (show exponent (bulkK0 β) C+2 ≤ D from le_max_left _ _),
    mul_le_mul_of_nonneg_left (show 2 ≤ (A.n:ℝ) by linarith [a.sample]) hd]

end Point

/-- Two named endpoints, with one realizing history for both of them. -/
structure Joint (A : Cover.Family) where
  R : Trial A
  i : Fin A.n
  j : Fin A.n

namespace Joint
variable {A : Cover.Family} {β u L M E C : ℝ}
abbrev left (x : Joint A) : Point A := ⟨x.R,x.i⟩
abbrev right (x : Joint A) : Point A := ⟨x.R,x.j⟩
def close (u b : ℝ) (x y : Joint A) :=
  Point.near u b x.left y.left ∧ Point.near u b x.right y.right

theorem distance {x y : Joint A} {b t : ℝ} (h : close u b x y) (ht : t ∈ Icc 0 u) :
    |x.R.P.r x.i x.j t - y.R.P.r y.i y.j t| ≤ 2*b := by
  have h₁ : ‖x.R.P.X x.i t - y.R.P.X y.i t‖ ≤ b :=
    (norm_fst_le (x.left.path t - y.left.path t)).trans (h.1 _ ht)
  have h₂ : ‖x.R.P.X x.j t - y.R.P.X y.j t‖ ≤ b :=
    (norm_fst_le (x.right.path t - y.right.path t)).trans (h.2 _ ht)
  apply (abs_norm_sub_norm_le _ _).trans
  rw [show x.R.P.y x.i x.j t - y.R.P.y y.i y.j t = (x.R.P.X x.i t-y.R.P.X y.i t) -
    (x.R.P.X x.j t-y.R.P.X y.j t) by
      change (x.R.P.X x.i t - x.R.P.X x.j t) - (y.R.P.X y.i t - y.R.P.X y.j t) = _
      abel,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

/-- Joint version of l:poly, coarse part. P may impose further restrictions
on the endpoint pair, including fixed labels or a fixed nearest-time test. -/
theorem lemma_poly_coarse (h : Uniform (bulkK0 β) L M E C) (a : Point.Ready A β)
    (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E)
    (hu : u ∈ A.I) (hβ : 0 < β) (hb : β ≤ 1/10)
    (P : Joint A → Prop) (hP : ∀ x, P x → Point.Window β u x.R) :
    Covered P ((A.n:ℝ)^(2*Point.cost β C)) (close u (2*((C+4)*Point.tolerance A.n β))) := by
  obtain ⟨S,hs,_,hit⟩ := Point.all_points h a hL hM hE hu hβ hb
  let r := Point.near (A:=A) u ((C+4)*Point.tolerance A.n β)
  refine Covered.realize (S ×ˢ S) ?_
    (fun x w => r x.left w.1 ∧ r x.right w.2) ?_ ?_
  · rw [Finset.card_product,Nat.cast_mul,two_mul,Real.rpow_add a.pos]
    exact mul_le_mul hs hs (Nat.cast_nonneg _) (Real.rpow_nonneg a.pos.le _)
  · intro x hx
    obtain ⟨l,hl,hl'⟩ := hit x.left (hP _ hx)
    obtain ⟨r,hr,hr'⟩ := hit x.right (hP _ hx)
    exact ⟨(l,r),Finset.mem_product.mpr ⟨hl,hr⟩,hl',hr'⟩
  · rintro x y z _ _ ⟨hl,hr⟩ ⟨hl',hr'⟩
    rw [two_mul]
    exact ⟨hl.add hl'.symm,hr.add hr'.symm⟩

end Joint

end
end NewtonI.Net
