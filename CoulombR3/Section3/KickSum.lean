import CoulombR3.Section3.KickPrimitive
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}

namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}

variable {i₀ j₀ : Fin n} {p : RoughPin} {f : ℝ → R3}
lemma Signal.int (x : Signal B P A C i₀ f) : Integrable f := by
  rcases x with ⟨rfl,-⟩|⟨_,_,_,_,_,rfl⟩
  · exact integrable_zero ..
  exact force_int ..

lemma Signal.negative (x : Signal B P A C i₀ f) (h : s ≤ 0) : f s = 0 := by
  rcases x with ⟨rfl,-⟩|⟨_,_,_,_,_,rfl⟩
  · rfl
  unfold force
  rw [indicator_of_notMem (show s ∉ Ioc 0 B.T from fun m => h.not_gt m.1)]

lemma sum_rest (x : w.Prefixes B A P) (m : Accurate w B A P)
    (hs : s ∈ Icc 0 P.t₁) (S : Finset (Fin n)) (z : S ⊆ strong w B A P i₀)
    (h : ∀ j ∈ S, ¬hard B A P i₀ j) :
    ‖∑ j ∈ S, ∫ r in (0:ℝ)..s, Restoration.single P i₀ j r‖ ≤ 2*bulkK0 w.β * tol n := by
  refine (norm_sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _
    (fun j hj => m.light x hs (adj_strong.mp (z hj)).1 (h j hj))).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ((Finset.card_le_card z).trans (m.card _).le))
    (tol_nn _ (by positivity))

lemma Signal.from_start (u : Signal B P A C i₀ f) (x : w.Prefixes B A P)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (ap : 0 < A)
    (m : Accurate w B A P) (hs : s ∈ Icc 0 P.t₁) :
    ‖unpaid B P i₀ s - ∫ r in (0:ℝ)..s, f r‖ ≤ cost w n := by
  let S := strong w B A P i₀
  have r := m.unpaid x hs i₀
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (le_trans (add_le_add r le_rfl) ?_)
  have nn := tol_nn (n:ℝ) (by positivity)
  unfold cost
  rcases u with ⟨rfl,a⟩|⟨j,p,ne,b,y,rfl⟩
  · have h := sum_rest x m hs S Subset.rfl fun j hj => a j (adj_strong.mp hj).1
    simp only [Pi.zero_apply,intervalIntegral.integral_zero,sub_zero]
    linarith only [h,nn]
  have h : j ∈ S := by
    have pn : 1 ≤ P.N := by rw [(physical x.first).size]; exact_mod_cast (by omega : 1 ≤ n)
    exact adj_strong.mpr ⟨ne,(Real.rpow_le_rpow_of_exponent_le pn
      (show w.β ≤ 7/10 by linarith [w.hβγ,w.hγ])).trans_lt b⟩
  have rest := sum_rest x m hs (S.erase j) (Finset.erase_subset ..) (fun i hi g =>
    (Finset.mem_erase.mp hi).1 (unique_partner x hn hc ap (adj_strong.mp
      (Finset.mem_erase.mp hi).2).1 ne g b))
  rw [← Finset.sum_erase_add _ _ h,add_sub_assoc]
  refine (add_le_add le_rfl ((norm_add_le ..).trans (add_le_add rest (y.pay x hs)))).trans ?_
  exact le_of_eq (by ring)

end Kick

end
end CoulombR3.Section3.TreeVolume
