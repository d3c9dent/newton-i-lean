import CoulombR3.Section3.CoordinatesMove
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
variable {J i : ℕ} {W : CoordPowers J} {N σ A g δ X : ℝ} {p : LocalTestParams}

def level (W : CoordPowers J) (i : ℕ) :=
  if h : i < J then 2*W.b ⟨i,h⟩ else 100*((W.G:ℝ)+1)*(W.ε+W.ν')
def cap (W : CoordPowers J) (i : ℕ) (N : ℝ) := N^(level W i)

lemma floor_level (W : CoordPowers J) (i : ℕ) :
    100*((W.G:ℝ)+1)*(W.ε+W.ν') ≤ level W i := by
  unfold level; split
  · rename_i h
    linarith [W.eps_nu_lt_a_div ⟨i,h⟩,W.ha_le_b ⟨i,h⟩,W.ha_pos ⟨i,h⟩]
  exact le_rfl

lemma roof_level (W : CoordPowers J) (j : 0 < J) (i : ℕ) :
    level W i < (W.ν/1000)/1000 := by
  unfold level; split
  · rename_i h
    linarith [W.b_lt_chi_div ⟨i,h⟩,W.hb_pos ⟨i,h⟩]
  linarith [W.eps_nu_lt_a_div ⟨0,j⟩,W.ha_le_b ⟨0,j⟩,W.b_lt_chi_div ⟨0,j⟩,W.ha_pos ⟨0,j⟩]

lemma next_level (W : CoordPowers J) (h : i < J) :
    level W (i+1) < W.a ⟨i,h⟩/100 := by
  unfold level; split
  · rename_i k
    linarith [W.hb_step i k,W.ha_pos ⟨i,h⟩]
  have e : i = J-1 := by omega
  subst i
  linarith [W.hlast (by omega),W.ha_pos ⟨J-1,h⟩]

lemma extra_room {a χ : ℝ} (h : χ/1000 < a/2) (d : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ X, 0 ≤ X → X ≤ N^(χ/1000) →
      Room X (2*X) 0 (extra a N) δ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    vanish (show χ/1000+(-a/2) < 0 by linarith) (show (0:ℝ) ≤ 96 by norm_num)
      (lt_min d (by norm_num : (0:ℝ) < 1))] with N nn y
  intro X p q
  rw [Real.rpow_add nn] at y
  have e := mul_le_mul_of_nonneg_right q (show 0 ≤ N^(-a/2) by positivity)
  unfold extra
  refine ⟨le_rfl,by positivity,?_,by simp,?_⟩
  · linarith only [e,(le_min_iff.mp y).2]
  linarith only [e,(le_min_iff.mp y).1]

structure Bands (W : CoordPowers J) (p : LocalTestParams) (A σ g N δ : ℝ) : Prop where
  nn : 1 < N
  atSlot : ∀ i : Fin J, Slot A (W.a i) (W.b i) σ g N δ
  next : ∀ i (h : i < J), 2*cap W (i+1) N ≤ start (W.a ⟨i,h⟩) N
  top : ∀ i ≤ J, 2*cap W i N ≤ N^(p.chi/1000)
  prescribed : ∀ X, 0 ≤ X → X ≤ N^(p.chi/1000) → Room X (2*X) 0 (extra p.a N) δ

end
end CoulombR3.Section3.Coordinates
