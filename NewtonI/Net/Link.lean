import NewtonI.Net.Group

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Net
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Physical Physical.Prefix CoulombR3.Section2 Occupation
open scoped Classical
set_option maxRecDepth 3500

namespace Selection
variable {A : Cover.Family} {k : ℕ} (D : Selection A k) {u t b : ℝ} {i j : Fin k}

abbrev edge (h : i ≠ j) := Edge.make (D.label.injective.ne h)
lemma orient (h : i ≠ j) (v : ℝ) :
    ‖D.X i v - D.X j v‖ = D.P.r (D.edge h).l (D.edge h).r v := by
  unfold edge
  rcases Edge.orientation (D.label.injective.ne h) with ha|ha
  · rw [ha.1,ha.2]; rfl
  · rw [ha.1,ha.2]; exact norm_sub_rev _ _

lemma hit_eq (hu : u ∈ D.P.J) (h : i ≠ j) (m : ℕ) :
    meetings (D.group hu) i j m = D.R.cells (D.edge h) k u m := by
  rw [meetings,near,D.group_scale,Trial.cells,Trial.hit]
  have hr : (D.group hu).r i j = D.P.r (D.edge h).l (D.edge h).r :=
    funext (D.orient h)
  rw [hr]
  rfl

theorem sparse (s : D.R.Stopped) (a : D.R.traceSize) (hu : u ∈ D.P.J) (hp : 0 < u)
    {B : ℕ} (h : ∀ i j, D.keep i j = true → ∀ h : i ≠ j, ∀ m,
      (D.R.cells (D.edge h) k u m).card ≤ B) : Sparse (D.group hu) (k*k*B) := by
  apply sparse_of_cells _ hp
  · rintro i j ⟨_,hne⟩ t ht
    rw [D.group_scale,show (D.group hu).r i j t = _ from D.orient hne t]
    exact D.R.density_bound s a _ (D.sub hu ht)
  · rintro i j ⟨hm,hne⟩ m
    rw [D.hit_eq hu hne m]
    exact h i j hm hne m

def ordinary := ∀ i j, D.keep i j = true → ∀ h : i ≠ j, D.R.passing (D.edge h)

theorem fine (s : D.R.Stopped) (a : D.R.traceSize) (hu : u ∈ D.P.J) (hp : 0 < u)
    (ha : 8*(Net.factor k)^2 ≤ A.b) :
    Sparse (D.group hu) (k*k*Trial.levelCost k D.R.q.K A.b) := by
  apply D.sparse s a hu hp
  intro i j _ h m
  exact D.R.cell_count s a.1.1 (D.edge h) (Nat.zero_lt_of_lt i.isLt) ha hp hu.2 m

theorem coarse (s : D.R.Stopped) (a : D.R.traceSize) (hu : u ∈ D.P.J) (hp : 0 < u)
    (ho : D.ordinary) :
    Sparse (D.group hu) (k*k*Trial.passageCost k) := by
  apply D.sparse s a hu hp
  intro i j hij h m
  exact D.R.passing_count s (ho i j hij h) (Nat.zero_lt_of_lt i.isLt) hp hu.2 m

end Selection

end
end NewtonI.Net
