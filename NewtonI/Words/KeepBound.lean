import NewtonI.Words.Layer

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

variable {X : Type} [Fintype X] {G' : SimpleGraph X}
  {D H : G'.Subgraph} {Reg B : Set (Sym2 X)} {m R M b k' : ℕ}
  {p a L T s d u v C : ℝ}

def complexity (R M k : ℕ) := Route.cost R M + 4*R*k
def mixCost (u v a L : ℝ) (R k' : ℕ) := (max 1 (u * max 1 ((v*a*L)⁻¹))) ^ (2*R*k')

theorem keep_bound (F : Frame D H B) (P Q : Layer D H R k' m p)
    (hm : 0 < m) (hn : (support H).card ≤ 200*m)
    (hp : 1 ≤ p) (hs : 0 ≤ s) (ht : s ≤ T)
    (ha : 0 < a) (hl : 0 < L) (hu : 0 ≤ u) (hv : 0 < v)
    (bin : ℝ → Fin m) (hb : Measurable bin) (f : Sym2 X → ℝ → ℝ≥0∞)
    (hf : ∀ e, Measurable (f e)) (hw : P.Bound Q s a L u v bin f) (Reg : Set (Sym2 X))
    (M : ℕ) (C : ℝ) (hC : complexity R M k' ≤ C) :
    keptValue D H Reg B R M f s bin ≤
      ENNReal.ofReal ((max 1 T)^R * walkLn R (support D).card T * mixCost u v a L R k' *
        (2*v*a*L)^(support D).card * Real.sqrt (P.F hm C * Q.F hm C)) := by
  have hx : Route.cost R M + 2*((P.U ∪ Q.U).card:ℝ) ≤ C := by
    have hh : ((P.U ∪ Q.U).card:ℝ) ≤ 2*R*(k':ℝ) := by exact_mod_cast P.combined Q
    unfold complexity at hC
    linarith
  have hz := zero_lt_one.trans_le hp
  have h := kept_integral (R:=R) hm D (Realized D H Reg B R M) (legal F.sub hm C)
    hp hs ht ha hl hu hv f hf bin hb P.w Q.w P.nn Q.nn P.U Q.U P.sub Q.sub
    (fun _ h => legal_of_realized F hm hn h _ C hx)
    P.h P.τ Q.h Q.τ P.pos Q.pos
    (fun t _ => words_lags P.nonneg hz P.lag t)
    (fun t _ => words_lags Q.nonneg hz Q.lag t)
    hw.1 hw.2
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hq := walkLn_nonneg R (support D).card (hs.trans ht)
  have hx' : 0 ≤ u * max 1 ((v*a*L)⁻¹) := by positivity
  have hh : (u * max 1 ((v*a*L)⁻¹))^(P.U ∪ Q.U).card ≤ mixCost u v a L R k' :=
    (pow_le_pow_left₀ hx' (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (P.combined Q))
  have hi := mul_le_mul (P.comparison F hm C) (Q.comparison F hm C)
    (restricted_nn D (capFactor_pos ..).le Q.nn _) (P.F_nn hm C)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (mul_nonneg (by positivity) hq)) (by positivity))
    (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _)
    (by unfold mixCost; positivity)

end
end NewtonI.Words
