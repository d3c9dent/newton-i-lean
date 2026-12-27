import CoulombR3.Section3.CoordinatesFinal
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open PinMoment
variable {N X Y P η δ K J x y e p A C σ α ε w b : ℝ}

def start (w N : ℝ) := N^(w/100)
def finish (b N : ℝ) := N^(2*b)
def cheap (A w N : ℝ) := 4*(4*A*Real.log N*N^(-w))
def batch (g w N : ℝ) := g*(4*N^(-3*w/2))
def extra (a N : ℝ) := 4*(4*N^(-a/2))
def prior (A b X N : ℝ) := 4*X*(4*A*Real.log N*N^b)
def delay (A b X σ N : ℝ) := 32*X*(4*A*Real.log N*N^b)*(2*N^(-σ))

theorem ord_room (a : 0 ≤ A) (u : 0 < w) (v : w < b)
    (s : b ≤ σ/2000) (d : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, Room (start w N) (finish b N)
      (prior A b (start w N) N) (delay A b (start w N) σ N) δ := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    log_budget (show w/100+b < 3*b/2 by linarith) (show 0 ≤ 16*A by positivity) 1,
    room d (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 16)
      (show w/100+3*b/2 < 2*b by linarith)
      (show w/100+3*b/2+(3*b/2-σ) < 0 by linarith)] with N nn h q
  have np : 0 < N := by linarith
  have lp := Real.log_pos nn
  have p : prior A b (start w N) N ≤ N^(3*b/2) := by
    rw [Real.rpow_add np,pow_one] at h
    unfold prior start
    linarith only [h]
  refine q _ _ (by unfold prior start; positivity) (by unfold delay start; positivity) ?_ ?_
  · linarith only [p,Real.one_le_rpow nn.le (by linarith : 0 ≤ 3*b/2)]
  rw [sub_eq_add_neg,Real.rpow_add np]
  have f := mul_le_mul_of_nonneg_right p (show 0 ≤ N^(-σ) by positivity)
  unfold delay; unfold prior at f; linarith only [f]

structure Slot (A w b σ g N δ : ℝ) : Prop where
  low : Room (start w N) (finish b N) 0 (cheap A w N) δ
  sync : ∀ m : ℝ, 0 ≤ m → m ≤ g → Room (start w N) (finish b N) 0 (batch m w N) δ
  ord : Room (start w N) (finish b N)
      (prior A b (start w N) N) (delay A b (start w N) σ N) δ

theorem slot (a : 0 ≤ A) (u : 0 < w) (v : w < b)
    (s : b ≤ σ/2000) (d : 0 < δ) {g : ℝ} (gp : 0 ≤ g) :
    ∀ᶠ N : ℝ in atTop, Slot A w b σ g N δ := by
  filter_upwards [eventually_gt_atTop (1:ℝ),ord_room a u v s d,
    log_budget (show -w < -w/2 by linarith) (show 0 ≤ 16*A by positivity) 1,
    power' (show -3*w/2 < -w/2 by linarith) (show 0 ≤ 4*g by positivity),
    room d (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
      (show w/100+0 < 2*b by linarith) (show w/100+0+(-w/2) < 0 by linarith)] with N nn o l f q
  have np : 0 < N := by linarith
  have lp := Real.log_pos nn
  have gen := q 0 _ le_rfl (show 0 ≤ N^(-w/2) by positivity) (by simp) (by simp)
  refine ⟨gen.mono (by positivity) le_rfl le_rfl (by unfold cheap; positivity) ?_,?_,o⟩
  · rw [pow_one] at l
    unfold cheap; linarith only [l]
  intro m mp mg
  refine gen.mono (by positivity) le_rfl le_rfl (by unfold batch; positivity) ?_
  unfold batch
  exact (mul_le_mul_of_nonneg_right mg (by positivity : 0 ≤ 4*N^(-3*w/2))).trans
    ((le_of_eq (by ring)).trans f)

end
end CoulombR3.Section3.Coordinates
