import NewtonI.Series.Bound
import NewtonI.Dress.Profile

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Series
noncomputable section
set_option maxHeartbeats 950000

open scoped Classical
set_option maxRecDepth 3500
variable {ι : Type*} {k m : ℕ} {S : Finset ι} {w : ι → ℝ} {N c L ξ z : ℝ}

open Dress
variable {T t r p q M L' : ℝ} {f g : ℝ → ℝ}

/-- A finite collection of scalar coefficients bounds the given forcing,
with explicit product and total-mass budgets. -/
def Majorized (T r p M : ℝ) (f : ℝ → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (D : I → Charge 0 T),
    (∀ t ∈ Icc 0 T, f t ≤ total D t) ∧ price D r ≤ p ∧ sumMass D ≤ M

lemma Majorized.mono (h : Majorized T r p M f)
    (hle : ∀ t ∈ Icc 0 T, g t ≤ f t) : Majorized T r p M g := by
  obtain ⟨I,F,D,h,cs,sm⟩ := h
  exact ⟨I,F,D,fun t ht => (hle t ht).trans (h t ht),cs,sm⟩

lemma Majorized.add (hr : 0 < r) (hf : Majorized T r p M f) (hg : Majorized T r q L' g) :
    Majorized T r (p*q) (M+L') (fun u => f u + g u) := by
  obtain ⟨I,F,D,h,cs,sm⟩ := hf
  obtain ⟨J,G,A,k,ca,sa⟩ := hg
  let C := Sum.elim D A
  refine ⟨I ⊕ J,inferInstance,C,?_,?_,?_⟩
  · intro u hu
    rw [total,Fintype.sum_sum_type]
    exact add_le_add (h _ hu) (k _ hu)
  · rw [price,Fintype.prod_sum_type]
    exact mul_le_mul cs ca (zero_le_one.trans (price_ge A hr))
      (zero_le_one.trans ((price_ge D hr).trans cs))
  rw [sumMass,Fintype.sum_sum_type]
  exact add_le_add sm sa

lemma Majorized.trim (h : Majorized T r p M f) (ht : t ∈ Icc 0 T) :
    Majorized t r p M f := by
  obtain ⟨I,F,D,h,cs,sm⟩ := h
  exact ⟨I,F,fun i => (D i).trim (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1,
    fun _ hu => h _ (Icc_subset_Icc_right ht.2 hu),cs,sm⟩

def rate (N ξ : ℝ) := ξ * Real.log N /4
def headBound (N ξ : ℝ) := 4*N^ξ
def massBound (N ξ : ℝ) := Real.log N * N^ξ

lemma Sizes.rate_pos (h : Sizes N c ξ) : 0 < rate N ξ := by
  have := Real.log_pos (show 1 < N by linarith [h.n])
  have := h.x
  unfold rate
  positivity

def Admits (c ξ z : ℝ) := 0 ≤ z ∧ 12*z/ξ ≤ scale c ∧ z * Real.exp (4/c) ≤ 1
lemma admit_small (c ξ : ℝ) : ∀ᶠ z : ℝ in 𝓝[>] 0, Admits c ξ z := by
  have ht : Tendsto (fun z : ℝ => 12*z/ξ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((continuous_const (y:=(12:ℝ))).mul continuous_id).div_const ξ).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  have hr : Tendsto (fun z : ℝ => z*Real.exp (4/c)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [Pi.mul_def] using (continuous_id.mul (continuous_const (y:=Real.exp (4/c)))).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (Real.exp_pos (-12/c))),
    hr.eventually (gt_mem_nhds zero_lt_one)] with z hz ht' hr'
  exact ⟨le_of_lt hz,le_of_lt ht',le_of_lt hr'⟩

end
end NewtonI.Series
