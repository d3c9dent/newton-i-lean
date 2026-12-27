import CoulombR3.Section3.DiagonalGap
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V]

open Exterior Filter
open scoped Interval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b t : ℝ} {f g F G : ℝ → E}

variable {s : ℝ} {J D : Family V} {x y z : E × E} {k : Kernel V}

def Slot.shift (u : Slot s) (a : ℝ) : Slot s where
  times := (fun t => t-a) ⁻¹' u.times
  measurable := u.measurable.preimage (measurable_id.sub measurable_const)
  offset := if u.rev then u.offset+a else u.offset-a
  rev := u.rev
  valid := by
    intro t ht
    change (if u.rev then _ else _) ∈ _
    convert u.valid (show t-a ∈ u.times from ht) using 1
    split <;> simp_all only <;> ring

lemma Slot.shift_pull (u : Slot s) (a : ℝ) (K : ℝ → ℝ≥0∞) (t : ℝ) :
    (u.shift a).pull K t = u.pull K (t-a) := by
  have eq : (u.shift a).clock t = u.clock (t-a) := by
    unfold clock shift
    dsimp only
    split <;> ring
  by_cases h : t-a ∈ u.times
  · have l : t ∈ (u.shift a).times := h
    simp [pull,l,h,eq]
  have l : t ∉ (u.shift a).times := h
  simp [pull,l,h]

def chainSlot (J : Family V) (a : ℝ) (u v : Sym2 V → Slot s) (e : Sym2 V) :=
  if e ∈ J then u e else (v e).shift a

def chainField (J D : Family V) (a : ℝ) (M N : Field V E) : Field V E :=
  fun e => splice a (fun t => if e ∈ J then M e t else 0)
    (fun t => if e ∈ D then N e t else 0)

omit [Fintype V] in
lemma chain_acc (h : Disjoint J D) (a : ℝ) (M N : Field V E) (X Y : ℝ → E) :
    acc (J ∪ D) (chainField J D a M N) (splice a X Y) =
      splice a (acc J M X) (acc D N Y) := by
  funext t
  unfold acc chainField splice
  rw [Finset.sum_union h]
  by_cases ht : t ≤ a
  · rw [Finset.sum_congr (s₂:=J) (g:=fun e => M e t (X t)) rfl
      (fun e he => by simp [ht,he]),Finset.sum_eq_zero
      (s:=D) (fun e he => by simp [ht,Finset.disjoint_left.mp h.symm he])]
    simp [ht]
  rw [Finset.sum_eq_zero (s:=J) (fun e he => by simp [ht,Finset.disjoint_left.mp h he])]
  simp only [ht,↓reduceIte,zero_add]
  apply Finset.sum_congr rfl
  intro e he
  simp [he]

omit [Fintype V] in
lemma chain_dom (p : Run V E k s J a x y) (q : Run V E k s D b y z)
    (h : Disjoint J D) : ∀ e ∈ J ∪ D, ∀ t ∈ Icc 0 (a+b),
    ‖chainField J D a p.M q.M e t‖ₑ ≤ twice (pulled (chainSlot J a p.slot q.slot) k) e t := by
  intro e he t ht
  by_cases et : t ≤ a
  · by_cases ej : e ∈ J
    · simpa [chainField,splice,et,ej,twice,pulled,chainSlot] using p.dom e ej t ⟨ht.1,et⟩
    simp [chainField,splice,et,ej,← ofReal_norm]
  by_cases ed : e ∈ D
  · have ej := Finset.disjoint_left.mp h.symm ed
    have tb : t-a ∈ Icc 0 b := ⟨by linarith,by linarith [ht.2]⟩
    simpa [chainField,splice,et,ej,ed,twice,pulled,chainSlot,Slot.shift_pull] using q.dom e ed _ tb
  simp [chainField,splice,et,ed,← ofReal_norm]

def Run.append (p : Run V E k s J a x y) (q : Run V E k s D b y z)
    (h : Disjoint J D) : Run V E k s (J ∪ D) (a+b) x z where
  slot := chainSlot J a p.slot q.slot
  M := chainField J D a p.M q.M
  X := splice a p.X q.X
  W := splice a p.W q.W
  c := splice a p.c (fun t => p.c a + q.c t)
  d := splice a p.d q.d
  pos := add_nonneg p.pos q.pos
  init := by simp [splice,p.pos,p.init]
  speed := by
    intro t
    unfold splice
    split
    · exact p.speed t
    exact q.speed _
  start := by simp [splice,p.pos,p.start]
  finish := by
    rw [splice_end q.pos (p.finish.1.trans q.start.1.symm),
      splice_end q.pos (p.finish.2.trans q.start.2.symm)]
    exact q.finish
  dom := chain_dom p q h
  clock := p.clock.append (q.clock.add_const (p.c a)) p.pos q.pos (by simp [q.init])
  position := by
    apply (p.position.append q.position p.pos q.pos
      (p.finish.1.trans q.start.1.symm)).congr (add_nonneg p.pos q.pos)
    intro t _
    by_cases ht : t ≤ a <;> simp [splice,ht]
  velocity := by
    rw [chain_acc h]
    exact p.velocity.append q.velocity p.pos q.pos (p.finish.2.trans q.start.2.symm)

end
end CoulombR3.Section3.Diagonal
