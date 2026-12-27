import CoulombR3.Section3.DiagonalPairMass
import CoulombR3.Section3.DiagonalImpulse
import CoulombR3.Section3.DiagonalPhysical
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter

def pulled {s : ℝ} (u : Sym2 V → Slot s) (k : Kernel V) : Kernel V := fun e => (u e).pull (k e)

variable {r : Rules V} {J : Family V} {s T C L U : ℝ} {k : Kernel V}
  {w : Sym2 V → ℝ}

omit [Fintype V] in
lemma transfer_bounded (u : Sym2 V → Slot s) (J : Family V) (S : ℝ)
    (bound : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e t, t ∈ Icc 0 s → k e t ≤ ENNReal.ofReal L') :
    ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e ∈ J, ∀ t ∈ Icc 0 S, twice (pulled u k) e t ≤ ENNReal.ofReal L' := by
  obtain ⟨b,hb,h⟩ := bound
  refine ⟨2*b,by positivity,?_⟩
  intro e _ t _
  by_cases a : t ∈ (u e).times
  · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    unfold twice pulled Slot.pull
    rw [indicator_of_mem a]
    exact mul_le_mul' le_rfl (h e _ ((u e).valid a))
  simp [twice,pulled,Slot.pull,a]

lemma transfer_envelope {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    (tr : Along r J P) (u : Sym2 V → Slot s) (S : ℝ) {reg : Set (Sym2 V)} {N σ : ℝ}
    (wm : WordMoments ⊤ reg N σ s C k)
    (mass : ∀ e, (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (L * w e))
    (inner : ∀ e ∈ J, e ∈ edges r.H → (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    Envelope r J (pulled u k) S C L U w := by
  obtain ⟨_,mk,z,hz⟩ := wm
  have h (e) := (u e).bound (k e) (mk e) (z e) S
  refine ⟨fun e => (h e).1,⟨fun e => (u e).inverse (z e),fun e he =>
    (h e).2.2.trans (hz e (tr.proper e he)).2.2⟩,?_⟩
  intro e he
  apply (h e).2.1.trans
  unfold coin
  split
  · exact inner e he ‹_›
  exact mass e

def Uniform (r : Rules V) (s T N ε ν : ℝ) (k : Kernel V) (joint : Sym2 V → Prop) : Prop :=
    ∀ {a b : V} {P : (⊤ : SimpleGraph V).Walk a b} {J : Family V}, Along r J P →
    ∀ {ν' : ℝ}, (ν' = 0 ∨ ν' = ν) → (∀ e ∈ J, e ∈ edges r.H → ν' = ν ∧ joint e) →
    ∀ (u : Sym2 V → Slot s) {S : ℝ}, S ≤ T →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E},
      PhaseEquation J S (twice (pulled u k)) M clock x v X W →
      ‖x‖ ≤ 1 → ‖v‖ ≤ 1 → ∀ t ∈ Icc 0 S, 2*(‖X t‖+‖W t‖) ≤ N^(6*ε+3*ν')

theorem uniform_of_physical {R : ℕ} {N A c ε α ν : ℝ} {reg : Set (Sym2 V)} {σ : ℝ}
    {joint : Sym2 V → Prop} (q : RangeData r R)
    (hw : ∀ e, 0 ≤ w e)
    (bag : ∀ (J : Family V) {a b : V} {P : (⊤ : SimpleGraph V).Walk a b},
      Along r J P → BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2*(1 + overhead r.n R C U T) ≤ N^ε)
    (wm : WordMoments ⊤ reg N σ s C k)
    (mass : ∀ e, (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (2*(L*A*Real.log N) * w e))
    (inner : ∀ e, joint e → (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (U*N^(3*ν)))
    (bound : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e t, t ∈ Icc 0 s → k e t ≤ ENNReal.ofReal L') :
    Uniform r s T N ε ν k joint := by
  intro a b P J tr ν' hν' hj u S ht E inst inst' M clock x v X W eq hx hv
  have ih (e) (he : e ∈ J) (h : e ∈ edges r.H) :
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (U*N^(3*ν')) := by
    rw [(hj e he h).1]
    exact inner e (hj e he h).2
  have vn : 0 ≤ ν' := by rcases hν' with rfl|rfl <;> simp_all only [le_refl]
  have vu : ν' ≤ 1 := by rcases hν' with rfl|rfl <;> linarith
  exact elapsed_bound tr q (transfer_envelope tr u S wm mass ih) hw (bag J tr) fact hc hl hA hu
    ht hn he he1 ha hnε vn vu count eq hx hv (transfer_bounded u J S bound)

end
end CoulombR3.Section3.Diagonal
