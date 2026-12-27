import NewtonI.Words.Fold
import CoulombR3.Section3.WordsBridge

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

/-- Data for one of the two histories on a real support D and its lift H. -/
structure Layer (D H : G'.Subgraph) (R k' m : ℕ) (p : ℝ) where
  w : Sym2 X → Fin m → ℝ
  h : Sym2 X → ℝ
  τ : Sym2 X → ℝ
  U : Finset (Sym2 X)
  nn : ∀ e j, 0 ≤ w e j
  sub : U ⊆ support D
  count : U.card ≤ R*k'
  pos : ∀ e ∈ U, 0 < h e
  lag : LagLaw D (fun e => ∑ j, w e j) h τ R p U
  cap : capFactor p (fun e => ∑ j, w e j) D = capFactor p (fun e => ∑ j, w e j) H
  binary : ∀ e ∈ support H \ support D, 1 ≤ ∑ j, w e j

namespace Layer
variable (P Q : Layer D H R k' m p)

abbrev mass (e : Sym2 X) := ∑ j, P.w e j
abbrev two (e : Sym2 X) (j : Fin m) := P.w e j + prevWeight P.w e j
abbrev width (e : Sym2 X) (t : ℝ) := if e ∈ P.U then aFac P.U P.h P.τ e t else 0
abbrev F (hm : 0 < m) (C : ℝ) := supportF hm H (capFactor p P.mass H) P.w C
lemma nonneg (e : Sym2 X) : 0 ≤ P.mass e := Finset.sum_nonneg (fun _ _ => P.nn _ _)
lemma F_nn (hm : 0 < m) (C : ℝ) : 0 ≤ P.F hm C :=
  supportF_nonneg hm H (capFactor_pos ..).le P.w P.nn C

lemma comparison (F : Frame D H B) (hm : 0 < m) (C : ℝ) :
    restricted D (capFactor p P.mass D) P.w (legal F.sub hm C) ≤ P.F hm C := by
  rw [P.cap]
  exact extend_support F.sub hm C P.w P.nn (capFactor_pos ..).le P.binary

lemma combined : (P.U ∪ Q.U).card ≤ 2*R*k' :=
  (Finset.card_union_le _ _).trans ((Nat.add_le_add P.count Q.count).trans_eq (by ring))

def Bound (s a L u v : ℝ) (bin : ℝ → Fin m) (f : Sym2 X → ℝ → ℝ≥0∞) :=
  (∀ e ∈ P.U ∪ Q.U, (∫⁻ t in Icc 0 s, f e t * ENNReal.ofReal (P.width e t + Q.width e t)) ≤
     ENNReal.ofReal (u*Real.sqrt (P.mass e*Q.mass e))) ∧
  (∀ e ∈ support D \ (P.U ∪ Q.U), ∀ j : Fin m,
    (∫⁻ t in Icc 0 s ∩ bin ⁻¹' {j}, f e t) ≤
      ENNReal.ofReal (v*a*L*Real.sqrt (P.two e j * Q.two e j)))

end Layer

end
end NewtonI.Words
