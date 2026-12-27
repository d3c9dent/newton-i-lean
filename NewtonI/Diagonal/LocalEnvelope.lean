import CoulombR3.Section3.DiagonalPaper
import CoulombR3.Section3.DiagonalImpulse

/- Local versions of the Coulomb diagonal envelope. Mass and first-moment
hypotheses are required only on the edges that actually appear in `J`. -/
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter

variable {r : Rules V} {J : Family V} {s T C L U : ℝ} {k : Kernel V}
  {w : Sym2 V → ℝ}

/-- Local mass form of `transfer_envelope`. The exterior mass bound is
required only on `outer r J`. -/
lemma transfer_envelope_local {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    (tr : Along r J P) (u : Sym2 V → Slot s) (S : ℝ)
    (mk : ∀ e, Measurable (k e)) (z : Sym2 V → ℝ)
    (mom : ∀ e ∈ J, edgeMoment k z s e ≤ ENNReal.ofReal C)
    (mass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (L * w e))
    (inner : ∀ e ∈ J, e ∈ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    Envelope r J (pulled u k) S C L U w := by
  have h (e) := (u e).bound (k e) (mk e) (z e) S
  refine ⟨fun e => (h e).1, ⟨fun e => (u e).inverse (z e), fun e he =>
    (h e).2.2.trans (mom e he)⟩, ?_⟩
  intro e he
  apply (h e).2.1.trans
  unfold coin
  split
  · exact inner e he ‹_›
  · exact mass e he ‹_›

/-- Regular-edge envelope: every edge of `J` has first moment at most the
fixed step multiplier `C`. No global moment sum is used. -/
lemma transfer_envelope_regular {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    (tr : Along r J P) (u : Sym2 V → Slot s) (S : ℝ)
    (mk : ∀ e, Measurable (k e)) (z : Sym2 V → ℝ)
    (mom : ∀ e ∈ J, edgeMoment k z s e ≤ ENNReal.ofReal C)
    (mass : ∀ e ∈ J, e ∉ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal (L * w e))
    (inner : ∀ e ∈ J, e ∈ edges r.H →
      (∫⁻ t in Icc 0 s, k e t) ≤ ENNReal.ofReal U) :
    Envelope r J (pulled u k) S C L U w :=
  transfer_envelope_local tr u S mk z mom mass inner

/-- Elapsed bound from a local regular envelope. -/
theorem elapsed_bound_local {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    {A c U N ε α ν : ℝ} {R : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E}
    (tr : Along r J P) (q : RangeData r R)
    (env : Envelope r J k s C (2*(L*A*Real.log N)) (U*N^(3*ν)) w)
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (ht : s ≤ T) (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2*(1 + overhead r.n R C U T) ≤ N^ε)
    (p : PhaseEquation J s (twice k) M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (bounded : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e ∈ J, ∀ u ∈ Icc 0 s, twice k e u ≤ ENNReal.ofReal L') :
    ∀ t ∈ Icc 0 s, 2*(‖X t‖+‖W t‖) ≤ N^(6*ε+3*ν) :=
  elapsed_bound tr q env hw bag fact hc hl hA hu ht hn he he1 ha hnε hν hν1
    count p hx hv bounded

end
end CoulombR3.Section3.Diagonal
