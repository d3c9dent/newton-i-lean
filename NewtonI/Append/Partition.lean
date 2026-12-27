import NewtonI.Append.Enlarge

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Append
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {u v x y : V} {e f : Sym2 V} {n m j R : ℕ}
variable {w : Sym2 V → ℝ} {wl : Sym2 V → Fin m → ℝ} {M C : ℝ}
variable {D H J : Support V} {F : Finset (Sym2 V)}
local notation "rk" => CoulombR3.Section3.exteriorRank

lemma layers {α β : Type*} (s : Finset α) (U : Finset β) (p : α → β)
    (f : α → ℝ) (Y : ℝ) (h : ∀ a ∈ s, p a ∈ U)
    (hy : ∀ b ∈ U, ∀ t : Finset α, (∀ a ∈ t, a ∈ s ∧ p a = b) → ∑ a ∈ t, f a ≤ Y) :
    ∑ a ∈ s, f a ≤ U.card * Y := by
  have hp : Set.MapsTo p (↑s) ↑U := fun _ hh => h _ hh
  rw [← Finset.sum_fiberwise_of_maps_to hp]
  calc
    _ ≤ ∑ _ ∈ U, Y := by
      apply Finset.sum_le_sum
      intro b hb
      exact hy b hb _ fun _ ha => Finset.mem_filter.mp ha
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

def cells (n R : ℕ) : Finset (ℕ × ℕ) := Finset.range (n+1) ×ˢ Finset.range (R+1)

lemma cells_mem {n R i j : ℕ} : (i,j) ∈ cells n R ↔ i ≤ n ∧ j ≤ R := by
  simp [cells]

lemma cells_card (n R : ℕ) : (cells n R).card = (n+1)*(R+1) := by
  simp [cells]

section Data
variable {K : ℕ} {δ N c B ε : ℝ}

def rankBudget (K R : ℕ) (δ N M c B : ℝ) (F : Finset (Sym2 V)) (w : Sym2 V → ℝ)
    (wl : Sym2 V → Fin m → ℝ) :=
  ∀ j ≤ R, rankSum F (weightP (G:=(⊤ : SimpleGraph V)) M c B (Real.log N) w wl) j ≤
    N ^ rankThreshold K δ j

lemma fixed (hc : 0 < c) (hb : 0 < B) (hn : 1 < N) (hp : 0 ≤ C)
    (hw : ∀ e l, 0 ≤ wl e l) (P : rankBudget K R δ N M c B F w wl)
    (T : Finset (Support V)) (he : ∀ D ∈ T, D.edgeSet.ncard = n ∧ rk F D = j)
    (hs : (n:ℝ) ≤ 2*c*Real.log N) (hj : j ≤ R) (hz : C^2/B^2 ≤ ε) :
    ∑ D ∈ T, supportSumF M C w wl D ≤ Real.exp (2*(n:ℝ)/c) * N^(ε + rankThreshold K δ j) := by
  apply support_sum_abswords F hc hb hn hp w wl hw n j T (fun D h => (he D h).1)
    _ hs hz (P j hj)
  intro D h X eq
  subst D
  exact (he _ h).2

end Data

end
end NewtonI.Append
