import CoulombR3.Section3.MomentChord
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}

variable {H : Full n} {S : Set (Sym2 (Fin n))} {t : Times n} {k : ℕ}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}

structure Reading (L : Lane P B u p A d M) (H : Full n) (hn : 3 ≤ n)
    (hc : P.cls = fun _ => 0) (k : ℕ) (S : Set (Sym2 (Fin n))) (t : Times n) : Prop where
  time : ∀ i ∈ H.edgeSet, L.Allowed (labels hn hc i) (t i)
  interior : ∀ i ∈ H.edgeSet, i ∈ loopSupport H k → i ∈ S →
    Pins.weak B u L.base (labels hn hc i) → t i ∈ mid B A (labels hn hc i)

theorem reading (L : Lane P B u p A d M) {g b : ℕ} {ν : ℕ → ℝ} {r : Request n}
    (ok : Valid B u L.base A (labels hn hc) H g k b ν r)
    (slot : p.nu = ν r.slot) {h : 3 ≤ (n:ℝ)} {Z : ℝ}
    (ht : t ∈ eligible B u L.base A d M (labels hn hc) H h Z g k b ν r) :
    Reading L H hn hc k r.sync t := by
  constructor
  · intro i hi
    obtain ⟨cut,good⟩ := ht.1 i hi
    apply L.allowed (pr:= i ∈ r.prescribed) good
    rw [slot]
    exact (cut_spec ok hi cut).2.2
  intro i hi he m weak
  exact (cut_spec ok hi (ht.1 i hi).1).2.1 ⟨m,he,weak⟩

def synchronized (H : Full n) (S : Set (Sym2 (Fin n))) (C : Finset (Sym2 H.verts))
    (j : Sym2 H.verts) :=
  ∀ i ∈ C, i ≠ j → Reduction.Blocks.embedEdge H i ∈ S

open Reduction.Blocks

lemma mem_short {V : Type} [Fintype V] {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (h : loopSet G C) (a : C.card ≤ k) {j : Sym2 V} (m : j ∈ C) : j ∈ shortLoops G k :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,C,h,a,m⟩

theorem Chord.single {C : Finset (Sym2 H.verts)} {j : Sym2 H.verts} {a K v : ℝ}
    (ch : Chord B A a H hn hc C j) (L : Lane P B u p A d M)
    (r : Alignment P B u p A K) (s : SyncBudget p u k K A d a v P.N) (hv : v ≤ p.nu)
    (time : Reading L H hn hc k S t) (cnt : C.card ≤ k) (sync : synchronized H S C j)
    {i : Sym2 H.verts} (m : i ∈ C) (ne : i ≠ j) :
    P.N^(-(1/3:ℝ)+v) < (edge H hn hc i).initialScale ∧
    first (edge H hn hc j) (Icc 0 P.t₁) (pin (t (embedEdge H i))) ≤ perPin p K A d a P.N := by
  have lag := ch.lag L m ne
  have h : embedEdge H i ∈ loopSupport H k :=
    Finset.mem_image.mpr ⟨i,mem_short ch.loop cnt m,rfl⟩
  exact ⟨lag.unpaired L r s hv, lag.bill L r s (ch.adj L r) (time.time _ (ch.inside m))
    (time.interior _ (ch.inside m) h (sync _ m ne))⟩

end
end CoulombR3.Section3.PinMoment
