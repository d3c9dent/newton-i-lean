import CoulombR3.Section3.CoordinatesPrepared
import CoulombR3.Section3.MomentSwitch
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

variable {c : Scene H} {e : w.Tiny ε}

structure Admissible (w : Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M d A : ℝ) (k i : ℕ) (t : Pins.Times n) (S : Set (Sym2 (Fin n)))
    (H : Full n) (f : Sym2 (Fin n) → LocalEdge P) : Prop where
  gap : Pins.Gap H (fun j => (f j).initialScale) P.N w.ν i
  time : ∀ j ∈ H.edgeSet, t j ∈ Pins.domain B (f j) ∧
    ((Pins.centred B U A (f j) → t j ∈ Pins.centralBand B U (f j) (P.N^d)) ∧
    (Pins.recent B U w.base (f j) → t j ∈ Pins.recentBand B A (f j)) ∧
    (Pins.enforced B U A (f j) (w.ν i) False → t j ∈ Pins.centralBand B U (f j) M) ∨
      j ∉ S ∧ ((f j).dStar B.Tbar).real univ ≤ P.N^(-(w.q i).a/2))
  interior : ∀ j ∈ H.edgeSet, j ∈ Pins.loopSupport H k → j ∈ S →
    Pins.weak B U w.base (f j) → t j ∈ Pins.mid B A (f j)

lemma unrestrict (v : Pins.Valid B U w.base A (labels hn hc) H w.g k b w.ν r)
    (ht : t ∈ Pins.eligible B U w.base A d M (labels hn hc) H
      (by exact_mod_cast hn : 3 ≤ (n:ℝ)) Z w.g k b w.ν r) :
    Admissible w B U M d A k r.slot t r.sync H (labels hn hc) := by
  refine ⟨v.2.1,?_,fun j h a m g => (Pins.cut_spec v h (ht.1 j h).1).2.1 ⟨m,a,g⟩⟩
  intro j h
  obtain ⟨a,_,m,q⟩ := Pins.accepted B U w.base A d _ (ht.1 j h).2
  exact ⟨a,.inl ⟨m,q,fun e => (Pins.cut_spec v h (ht.1 j h).1).2.2 ⟨e.1,.inr (e.2.resolve_left id)⟩⟩⟩

variable {S : Set (Sym2 (Fin n))}

lemma Admissible.relaxed (h : Admissible w B U M d A k i t S H (labels hn hc))
    (L : Lane P B U (w.q i) A d M) (j) (m : j ∈ H.edgeSet) :
    L.Allowed (labels hn hc j) (t j) ∨
    (j ∉ S ∧ t j ∈ Pins.domain B (labels hn hc j) ∧
      ((labels hn hc j).dStar B.Tbar).real univ ≤ P.N^(-(w.q i).a/2)) := by
  have a : L.base.a = w.base.a := L.scale
  obtain ⟨b,⟨d₀,r,g⟩|⟨o,x⟩⟩ := h.time j m
  · refine .inl ⟨b,d₀,fun z => r ?_,fun z => g ⟨L.centre_of_match z,.inr (.inr z)⟩⟩
    unfold Pins.recent at z
    rwa [a] at z
  exact .inr ⟨o,b,x⟩

theorem Admissible.read (h : Admissible w B U M d A k i t S H (labels hn hc))
    (L : Lane P B U (w.q i) A d M) : ∃ u, Reading L H hn hc k S u ∧ EqOn u t S := by
  let u := S.piecewise t (fun j => PinMoment.middle B A (labels hn hc j))
  have eq : EqOn u t S := fun j hj => piecewise_eq_of_mem _ _ _ hj
  refine ⟨u,⟨?_,?_⟩,eq⟩
  · intro j m
    by_cases a : j ∈ S
    · rw [eq a]
      exact (h.relaxed L j m).resolve_right (fun z => z.1 a)
    unfold u
    rw [piecewise_eq_of_notMem _ _ _ a]
    exact L.allowed_median _
  intro j m o q e
  have a : L.base.a = w.base.a := L.scale
  unfold Pins.weak at e
  rw [a] at e
  rw [eq q]
  exact h.interior j m o q e

end Range

end
end CoulombR3.Section3.Coordinates
