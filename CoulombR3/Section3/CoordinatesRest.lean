import CoulombR3.Section3.CoordinatesMutual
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


open Sync PinMoment Reduction.Blocks
variable {P Q : GroupSystem n} {T : Twin P Q} {V : Set (Fin n)}
    {L : Layout V} {D : Path (duration P Q) (Op (State n))}
    {i j l : V} {x : R3} {u s t r Y ρ C δ : ℝ} {p : LocalTestParams}
    {S : Finset (Sym2 V)}

variable {U : Finset (Sym2 V)} {z : State n} {v : Seg (duration P Q)}

variable {W : Set ℝ} {Z : ℝ → State n} {q : ℝ}

lemma other_cost (ne : i ≠ j) (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (mw : MeasurableSet W) (sub : W ⊆ common P Q) (sub' : uIcc s q ⊆ W)
    (y : 0 ≤ Y) (w : ∀ v ∈ common P Q, ∀ l : V, ‖pos l (Z v)‖ ≤ Y)
    (iz : IntegrableOn Z (common P Q))
    (adj : (∫ v in W, neighbors T s(i.val,j.val) v) ≤ δ)
    (fb : (∫ v in common P Q, mass T.ha (T.feedback V) Z v) ≤ ρ*Y) :
    ‖∫ v in s..q, other T S U i j r v (Z v)‖ ≤ (10*δ+2*ρ)*Y := by
  have m := mass_int T.ha (T.feedback V) iz
  have k := (neighbors_cont T s(i.val,j.val)).integrableOn_Icc (μ:=volume)
  have a := (k.mono_set sub).const_mul (10*Y)
  have b := (m.mono_set sub).const_mul 2
  have l := (on_apply (other_cont T S U i j r).continuousOn iz).mono_set sub
  have h := cost_on sub' mw l (a.add b)
    (fun v hv => other_bound T ne hr no yes (sub hv) y (w _ (sub hv)))
  apply h.trans
  simp only [Pi.add_apply]
  rw [integral_add a b,integral_const_mul,integral_const_mul]
  have f := (setIntegral_mono_set m (Eventually.of_forall (fun _ => Finset.sum_nonneg
    (fun _ _ => norm_nonneg _))) (Eventually.of_forall sub)).trans fb
  exact (add_le_add (mul_le_mul_of_nonneg_left adj (by positivity))
    (mul_le_mul_of_nonneg_left f (by norm_num))).trans_eq (by ring)

def hit (i j l : V) (s t u : ℝ) : ℝ :=
  if (l = i ∨ l = j) ∧ between s t u then 1 else 0

lemma hit_nn (i j l : V) (s t u : ℝ) : 0 ≤ hit i j l s t u := by
  unfold hit; split <;> norm_num

lemma hit_diag (i j l : V) (s t : ℝ) : hit i j l s t t = 0 := by
  unfold hit between
  split_ifs <;> simp_all [min_def,max_def]; split_ifs at * <;> grind

lemma hit_bound (ne : i ≠ j) (l : V) (hx : ‖x‖ ≤ 1) (hs : u ≠ s)
    (hq : q = s ∨ between s t q) :
    ‖relative i j (impulse (fire l x) q u - impulse (fire l x) s u)‖ ≤ hit i j l s t u := by
  have e : ‖relative i j (fire l x)‖ ≤ 1 := by
    change ‖(fire l x i).2 - (fire l x j).2‖ ≤ 1
    have f : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    rw [fire_apply,fire_apply]
    split_ifs <;> simp_all
  by_cases a : l = i ∨ l = j
  · unfold hit impulse between at *
    split_ifs <;> simp_all <;> grind
  push Not at a
  have eq : relative i j (fire l x) = 0 := by
    change (fire l x i).2 - (fire l x j).2 = _
    rw [fire_apply,fire_apply,ite_eq_right (show i.val ≠ l.val from fun v => a.1 (Subtype.ext v.symm)),
      ite_eq_right (show j.val ≠ l.val from fun v => a.2 (Subtype.ext v.symm))]
    exact sub_self _
  unfold impulse;split <;> split <;> simp [eq,hit,a]

end
end CoulombR3.Section3.Coordinates
