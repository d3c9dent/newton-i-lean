import CoulombR3.Section3.WordsWalk

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

/-- The full first-moment centre is used to select one occurrence.
The two local centres control all the other gaps. -/
structure Centers (E : Type*) where
  τ : E → ℝ
  a : E → ℝ
  b : E → ℝ
  U : E → ℝ
  one : ∀ e, 1 ≤ U e

abbrev Mark (E : Type*) := ℝ × E × Bool

namespace Centers
variable (C : Centers E) {p q : Mark E}

def near (e : E) (t : ℝ) := min |t - C.a e| |t - C.b e|
def d (e : E) (t : ℝ) := C.near e t + |t - C.τ e| / C.U e
def zone (p : Mark E) := (p.2.1,decide (|p.1-C.a p.2.1| ≤ |p.1-C.b p.2.1|))
def centre (x : E × Bool) := if x.2 then C.a x.1 else C.b x.1

lemma pos (e : E) : 0 < C.U e := zero_lt_one.trans_le (C.one e)
lemma npos (e : E) (t : ℝ) : 0 ≤ C.near e t := le_min (abs_nonneg _) (abs_nonneg _)
lemma d_near (e : E) (t : ℝ) : C.near e t ≤ C.d e t :=
  le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (C.pos e).le)
lemma dn (e : E) (t : ℝ) : 0 ≤ C.d e t := (C.npos e t).trans (C.d_near _ _)
lemma cd (e : E) : Continuous (C.d e) :=
  ((continuous_id.sub continuous_const).abs.min (continuous_id.sub continuous_const).abs).add
    ((continuous_id.sub continuous_const).abs.div_const _)
lemma full (e : E) (t : ℝ) : |t-C.τ e| ≤ C.U e * C.d e t :=
  (div_le_iff₀' (C.pos e)).mp (le_add_of_nonneg_left (C.npos _ _))

lemma near_eq (p : Mark E) : C.near p.2.1 p.1 = |p.1-C.centre (C.zone p)| := by
  simp only [near,centre,zone,decide_eq_true_eq]
  split
  · exact min_eq_left (by assumption)
  · exact min_eq_right (le_of_not_ge (by assumption))

def fee (S : Finset (E × Bool)) := ∏ z ∈ S, C.U z.1
lemma fee_pos (S : Finset (E × Bool)) : 0 < C.fee S :=
  Finset.prod_pos (fun _ _ => C.pos _)
lemma fee_erase {S : Finset (E × Bool)} (hp : C.zone p ∈ S) :
    C.fee S = C.U p.2.1 * C.fee (S.erase (C.zone p)) :=
  (Finset.mul_prod_erase S (fun z => C.U z.1) hp).symm

lemma fee_all (D : Finset E) :
    C.fee (D ×ˢ (Finset.univ : Finset Bool)) = ∏ e ∈ D, (C.U e)^2 := by
  rw [fee,Finset.prod_product]
  simp [sq]

end Centers

end
end NewtonI.Words
