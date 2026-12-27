import NewtonI.Net.Clean

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

/-- An endpoint with its entire realizing prefix. -/
structure Point (A : Cover.Family) where
  R : Trial A
  i : Fin A.n

namespace Point
variable {A : Cover.Family} {k : ℕ} {u b β : ℝ}
abbrev path (x : Point A) (t : ℝ) := x.R.P.z t x.i
def near (u b : ℝ) (x y : Point A) := ∀ t ∈ Icc 0 u, ‖x.path t - y.path t‖ ≤ b

lemma near.symm {x y : Point A} (h : near u b x y) : near u b y x :=
  fun _ ht => (norm_sub_rev _ _).le.trans (h _ ht)
lemma near.add {x y z : Point A} {c : ℝ} (h : near u b x y) (h' : near u c y z) :
    near u (b+c) x z := fun t ht =>
  (norm_sub_le_norm_sub_add_norm_sub _ (y.path t) _).trans (add_le_add (h _ ht) (h' _ ht))
lemma near.mono {x y : Point A} {c : ℝ} (h : near u b x y) (hl : b ≤ c) :
    near u c x y := fun t ht => (h t ht).trans hl

def Window (β u : ℝ) (R : Trial A) := R.Stopped ∧ R.traceSize ∧ R.trees β ∧
  R.L.lamStar ≤ β ∧ u ∈ R.P.J
def Clean (β u : ℝ) (x : Point A) := Window β u x.R ∧ x.R.clean x.i
def mark (i : Fin k) (D : Selection A k) : Point A := ⟨D.R,D.label i⟩
def slice (β u : ℝ) (k : ℕ) (x : Point A) :=
  Clean β u x ∧ (x.R.block β x.i).card = k

lemma clean_exists (x : Point A) (h : slice β u k x) :
    ∃ D : Selection A k, ∃ i : Fin k, mark i D = x ∧ D.ordinary ∧
      Eligible u ((A.n:ℝ)^(-(1/2:ℝ)+4*β)) D := by
  rcases h with ⟨⟨⟨s,a,ht,hβ,hu⟩,hc⟩,rfl⟩
  obtain ⟨i,hi⟩ := Trial.ordered_surj (self_mem_bulkStrongComponent (x.R.strong β) x.i)
  refine ⟨x.R.partialBlock β x.i,i,?_,x.R.ordinary s hβ hc,s,a,hu,?_⟩
  · change Point.mk x.R _ = x
    exact congrArg (Point.mk x.R) hi
  · intro j v hv
    exact x.R.partial_error s hβ ht x.i j (Icc_subset_Icc_right hu.2 hv)

lemma mark_close (i : Fin k) {D F : Selection A k} (h : Close u b b D F) :
    near u b (mark i D) (mark i F) := fun t ht =>
  max_le (h.1 i t ht) (h.2 i t ht)

def exponent (K : ℕ) (C : ℝ) := C*(price K 0+1)
abbrev tolerance (n : ℕ) (β : ℝ) := (n:ℝ)^(-(1/2:ℝ)+4*β)
variable {L M E C : ℝ}

theorem slice_cover (h : Uniform (bulkK0 β) L M E C) (hk : k ≤ bulkK0 β)
    (A : Cover.Family) (hL : A.D.B.L0 = L) (hM : A.M = M) (hE : A.D.B.Emax = E)
    (hn : 3 ≤ (A.n:ℝ)) (hu : u ∈ A.I) (hβ : 0 < β) :
    Covered (slice (A:=A) β u k)
      (k*(A.n:ℝ)^exponent (bulkK0 β) C) (near u (C*tolerance A.n β)) := by
  let Q (j : Fin k) (D : Selection A k) := D.ordinary ∧
    Eligible u (tolerance A.n β) D ∧ slice β u k (mark j D)
  let P (j : Fin k) (x : Point A) := ∃ D, Q j D ∧ mark j D = x
  refine Covered.indexed (Finset.univ : Finset (Fin k)) P
    (fun _ => (A.n:ℝ)^exponent (bulkK0 β) C) ?_ ?_ ?_
  · intro x
    constructor
    · intro hx
      obtain ⟨D,i,rfl,ho,he⟩ := clean_exists x hx
      exact ⟨i,Finset.mem_univ _,D,⟨ho,he,hx⟩,rfl⟩
    · rintro ⟨j,_,D,⟨_,_,hd⟩,rfl⟩
      exact hd
  · intro i _
    have hb : (A.n:ℝ)⁻¹ ≤ tolerance A.n β := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have ht := h.coarse hk A hL hM hE hn hu hb (Q i) (fun _ h => ⟨h.1,h.2.1⟩)
    apply ht.map (fun D _ => mark i D)
    · exact fun x => ⟨fun ⟨D,hD,he⟩ => ⟨D,hD,he⟩,fun ⟨D,hD,he⟩ => ⟨D,hD,he⟩⟩
    · exact fun _ _ _ _ h => mark_close _ h
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Point

end
end NewtonI.Net
