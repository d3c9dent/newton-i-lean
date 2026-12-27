import NewtonI.Words.Paid

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

variable [Fintype V] {m R M m₁ : ℕ} {D H : G.Subgraph} {Reg B : Set (Sym2 V)}

def enough (D : G.Subgraph) (Reg : Set (Sym2 V)) (m₁ : ℕ) (r : support D → ℕ) :=
  m₁ ≤ ∑ e : support D, if e.val ∈ Reg then r e else 0

def value (D H : G.Subgraph) (Reg B : Set (Sym2 V)) (R M m₁ : ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) :=
  series (support D) (fun E => Allowed D H Reg B R M E) (enough D Reg m₁) k s

def keptValue (D H : G.Subgraph) (Reg B : Set (Sym2 V)) (R M : ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (s : ℝ) (bin : ℝ → Fin m) :=
  ∫⁻ t in {t : support D → ℝ | (∀ e, t e ∈ Icc 0 s) ∧
       Realized D H Reg B R M (fun e => bin (t e))},
    (∏ e : support D, k e.val (t e)) * ENNReal.ofReal (sortedKeptGapProd (support D) t)

theorem fold (D H : G.Subgraph) (Reg B : Set (Sym2 V)) (R M m₁ : ℕ)
    (k : Sym2 V → ℝ → ℝ≥0∞) (hk : ∀ e, Measurable (k e))
    (C : Centers (Sym2 V)) (s : ℝ) (z : ℝ≥0∞) (hz : 1 ≤ z) (ht : z ≠ ⊤)
    (hf : ∀ e ∈ support D, moment k C s e ≠ ⊤)
    (hm : 0 < m) (bin : ℝ → Fin m) (hb : Measurable bin) (ho : MonotoneOn bin (Icc 0 s)) :
    value D H Reg B R M m₁ k s ≤
      2*(2:ℝ≥0∞)^(support D).card * (z⁻¹)^m₁ *
        keptValue D H Reg B R M (charged k C s z Reg) s bin := by
  let P := Realized (m:=m) D H Reg B R M
  have hs := summation (support D) Reg m₁ (fun E => Allowed D H Reg B R M E) (enough D Reg m₁)
    (fun _ h => h) k hk C s z hz ht hf (fun t => P (fun e => bin (t e)))
    (measurable_pattern P hb)
  have h := hs (fun _ _ J _ ha hv t hu _ => realize hm ha J hv.2.1
    (fun j => bin (t j)) (fun i j h => ho (hu.1 i) (hu.1 j) (hu.2.monotone h)))
  apply (series_le _ _ _ _ _).trans
  apply h.trans_eq
  rw [mul_right_comm _ _ ((z⁻¹)^m₁),mul_assoc _ _ (∫⁻ t in _, _),
    shift_charge]
  rfl

end
end NewtonI.Words
