import NewtonI.Selection.Extract

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing SimpleGraph
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u p d U : ℝ} {i j : Fin A.n}
variable {k : ℕ} {C D K r ρ a b ζ : ℝ}

variable (P : Ranks) {α ε c B : ℝ}
theorem Ranks.arbitrarily_small (P : Ranks) {u : ℝ} (hu : 0 < u) : ∃ a < u, P.Tilt a := by
  obtain ⟨a,ha,ht,hg⟩ := exists_alpha29 P.hk P.hd P.hu P.r
  refine ⟨min a (u/2),(min_le_right _ _).trans_lt (by linarith),lt_min ha (by positivity),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg P.r)) ht,?_⟩
  exact fun j hj => (min_le_left _ _).trans_lt (hg j hj)

def Boundary (c B α ε : ℝ) (H : Chart A) :=
  (∀ j ≤ 2,
    (∑ e ∈ boundary29 (R.marked P.ν) H.1.sub j,
      clipped29 (R.N^P.ζ) R.eventW H.1.sub e) ≤ R.N^ε * R.extSum P c B H j ∧
          R.N^ε * R.extSum P c B H j ≤ R.N^(2*ε-α*j)) ∧
    (∀ e, touching29 H.1.sub e →
      ((∀ x ∈ e, x ∈ H.1.sub.verts) → min (R.eventW e) (R.N^P.ζ) ≤ R.N^(2*ε-α)) ∧
      (¬(∀ x ∈ e, x ∈ H.1.sub.verts) → R.eventW e ≤ R.N^(2*ε)))

theorem boundary_eventual (ha : P.Tilt α) (he : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
    ∀ {A : Cover.Family}, A.n = n → ∀ R : Trial A,
    ∀ (H : Chart A) (D : (Complete A.n).Subgraph) (s : ℕ → ℝ), 0 < R.paperWeight P c B H →
    R.Chosen P c B α ε D s H → R.Boundary P c B α ε H := by
  filter_upwards [boundary_paper29 P.hk P.hd P.hu ha.1 he ha.2.1] with B h
  intro c hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h c hc)] with n hb
  intro A hn R H D s hp chosen
  subst n
  exact hb (A:=Complete A.n) (R.marked P.ν) (zero_lt_one.trans_le (R.cap_ge P)) _ R.event_pos
    _ R.part_nn R.part_sum H hp chosen.2.1 chosen.2.2.1 chosen.2.2.2.1

lemma rank_eq (H : Chart A) : R.rk P H = R.markRank P H.1.sub := by
  have c := (show H.1.sub.Connected from H.2).coe.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq H.1.sub.coe.edgeSet,coe_edgeSet_ncard] at c
  unfold rk markRank seedRank29 mark29 stampedRank edgeCount vertexCount distinguishedCount
  rw [← Nat.card_coe_set_eq H.1.sub.verts]
  omega

end
end NewtonI.Physical.Trial
