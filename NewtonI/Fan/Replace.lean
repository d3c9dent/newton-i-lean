import NewtonI.Fan.Mild
import NewtonI.Fan.Time
import NewtonI.Fan.List

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

open Physical.Trial
variable {x : Joint A} {e : Entry B A.n} {z : Fin A.n → PhasePoint} {W : FanWalk A.n}

def shiftCost (L C : ℝ) := max (tolerance C) (mildCost L)
lemma shift_nn (hc : 1 ≤ C) (L : ℝ) : 0 ≤ shiftCost L C :=
  le_trans (by unfold tolerance;linarith) (le_max_left _ _)

lemma replacement (h : FitsEntry C x e) (hB : A.D.B = B.toNewtonBackground)
    (s : x.R.Stopped) (hx : ∀ i, x.R.P.x i = z i)
    (hW : W.vert 0 = x.i ∧ W.vert (Fin.last W.nEdge) = x.j)
    (hi : internal x.R.w W) (i : Fin (W.nEdge+1)) :
    x.R.replacement e.time (shiftCost B.L0 C) (W.vert i)
      (W.pull_substitute B.toNewtonBackground e.left e.right (fun l => z l.1) i) := by
  intro t ht
  have hb := (fanInner_pos x.R.nn).le
  unfold FanWalk.pull_substitute
  split
  · rename_i ho
    have hh := x.R.mild_phase s (hi _ ho) (Icc_subset_Icc_right h.2.1.2 ht)
    rw [hB,hx] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)
  · rename_i ho
    have h₁ : tolerance C*fanInner A.n ≤ shiftCost B.L0 C*fanInner x.R.N :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hb
    split
    · rename_i hz
      have he : i = 0 := Fin.ext hz
      rw [he,hW.1]
      exact (h.2.2.2 _ ht).1.trans h₁
    · rename_i hz
      have he : i = Fin.last W.nEdge := by
        unfold FanWalk.IsInternal at ho
        apply Fin.ext
        simp only [Fin.val_last]
        omega
      rw [he,hW.2]
      exact (h.2.2.2 _ ht).2.trans h₁

lemma actual_hit (h : FitsEntry C x e) (hB : A.D.B = B.toNewtonBackground)
    (s : x.R.Stopped) (a : x.R.traceSize) (hx : ∀ i, x.R.P.x i = z i)
    (hc : 1 ≤ C) (hr : resolves x.R.N (shiftCost B.L0 C))
    (hW : W.vert 0 = x.i ∧ W.vert (Fin.last W.nEdge) = x.j)
    (hv : x.i = x.j → 3 ≤ W.nEdge)
    (hp : ∀ i : Fin W.nEdge, x.R.N^(-alpha0) ≤ x.R.w (W.vert i.castSucc) (W.vert i.succ))
    (hi : internal x.R.w W) :
    accepts e (FanCandidate.ofWalk W) z := by
  have hd := replacement h hB s hx hW hi
  apply accept
  · exact or_iff_not_imp_left.mpr fun hn => hv (Classical.byContradiction fun hne => hn (h.1.mp hne))
  · intro j
    exact x.R.edge_hit s a h.2.1 h.2.2.1 (shift_nn hc _) hr (hd _) (hd _) (hp j)

lemma bound {K : ℕ} (h : FitsEntry C x e) (hB : A.D.B = B.toNewtonBackground)
    (s : x.R.Stopped) (a : x.R.traceSize) (hx : ∀ i, x.R.P.x i = z i)
    (hc : 1 ≤ C) (hr : resolves x.R.N (shiftCost B.L0 C))
    (ht : FanExtendedTree x.R.w x.R.ws (x.R.N^(2:ℝ))) (he : EmptyTuple K e z)
    {m : ℕ} {walk : Fin m → FanWalk A.n} (hf : Family x.R.w x.i x.j walk) :
    m ≤ fanM0_80 K := by
  apply family_bound x.R.G.N_one x.R.ws ht hf he
  intro k hi
  exact actual_hit h hB s a hx hc hr (hf.ends k) (fun h => hf.cycle h k) (hf.present k) hi

end
end NewtonI.Fan
