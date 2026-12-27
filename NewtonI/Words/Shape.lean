import NewtonI.Words.Repeat

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace

namespace NewtonI.Words
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {E V : Type*} {G : SimpleGraph V}

namespace Route
variable [DecidableEq V] {l R M : ℕ} (W : ForceWalk G l)
variable (Reg B : Set (Sym2 V))

variable [Fintype V] {m : ℕ}
def meet (e f : Sym2 V) := e ≠ f ∧ ∃ x : V, x ∈ e ∧ x ∈ f

structure Bounded (R M : ℕ) : Prop where
  length : 0 < l
  disjoint : Disjoint B Reg
  arrival : entering W Reg B
  matching : IsMatching meet (W.support.edgeSet \ Reg)
  rank : (distinct W).card + 1 ≤ (Set.toFinite W.support.verts).toFinset.card + R
  binary : ((distinct W).filter fun e => e ∈ B).card ≤ R
  extras : repeats W Reg ≤ M

def cost (R M : ℕ) := 409 + 146 * (R:ℝ) + 8 * (M:ℝ)

theorem stamp_bound (h : Bounded W Reg B R M) (hm : 0 < m)
    (hn : (distinct W).card ≤ 200*m)
    (H : StampedSubgraph G (Fin m)) (he : H.sub = W.support)
    (S : Finset (Sym2 V))
    (K : Sym2 V → Fin l) (hk : ∀ e ∈ W.support.edgeSet, W.edges (K e) = e)
    (σ : Fin l → Fin m) (hs : Monotone σ ∨ Antitone σ)
    (hd : ∀ e ∈ W.support.edgeSet, e ∉ S → ∀ a, H.stamp e = some a →
      |((a:ℕ):ℝ)-(σ (K e):ℕ)| ≤ 1) :
    stampVariation H ≤ 409 + 144*(R:ℝ) + 8*(M:ℝ) + 2*S.card := by
  let H' : StampedSubgraph G (Fin m) := {
    sub := H.sub
    stamp := fun e => if e ∈ S ∧ e ∈ H.sub.edgeSet then some (σ (K e)) else H.stamp e
    stamp_support := by
      intro e
      split
      · rename_i hx; simp [hx.2]
      exact H.stamp_support e }
  have hh : H'.sub = W.support := he
  have hE : CoulombR3.Section2.edgeFinset H' = distinct W := by
    ext e; simp [distinct_eq,CoulombR3.Section2.edgeFinset,hh]
  have hr := h.rank
  have ht := (distinct_many W Reg).trans h.extras
  rw [← hE] at hr ht hn
  have hh' := lemma_3_1_walkshape_bounded (M:=M) hm h.length W H' hh Reg h.matching hr
  have hs' : ∀ e ∈ W.support.edgeSet, ∀ a, H'.stamp e = some a →
      |((a:ℕ):ℝ)-(σ (K e):ℕ)| ≤ 1 := by
    intro e hx a ha
    by_cases hz : e ∈ S
    · have : σ (K e) = a := by simpa [H',hz,he,hx] using ha
      simp [this]
    exact hd e hx hz a (by simpa [H',hz] using ha)
  have hh'' : ∀ (hf : ((CoulombR3.Section2.edgeFinset H').filter (many W Reg)).card ≤ M),
      stampVariation H' ≤ 409+144*(R:ℝ)+8*(M:ℝ) := by
    intro hf
    apply hh' _ hn K hk σ hs
    · exact hs'
    · convert hf using 2
      congr 1
      ext e
      refine and_congr_right fun _ => ?_
      unfold occurs
      apply iff_of_eq
      congr 2
      ext i
      simp
  have hl := stampVariation_change_set_le S H H' rfl
    (fun e he => by simp [H',he])
  linarith only [hh'' ht,(abs_le.mp hl).2]

/-- The lifted walk includes a single binary placeholder on each visit.
The time stamp at a binary may be chosen arbitrarily. -/
theorem lemma_walkshape (h : Bounded W Reg B R M) (hm : 0 < m)
    (hn : (distinct W).card ≤ 200*m)
    (H : StampedSubgraph G (Fin m)) (he : H.sub = W.support)
    (K : Sym2 V → Fin l) (hk : ∀ e ∈ W.support.edgeSet, W.edges (K e) = e)
    (σ : Fin l → Fin m) (hs : Monotone σ ∨ Antitone σ)
    (hd : ∀ e ∈ W.support.edgeSet, e ∉ B → ∀ a, H.stamp e = some a →
      |((a:ℕ):ℝ)-(σ (K e):ℕ)| ≤ 1) :
    (visits W B).card ≤ 2*R+M ∧ stampVariation H ≤ cost R M := by
  refine ⟨visit_bound W Reg B h.disjoint h.arrival h.rank h.binary h.extras,?_⟩
  let S := (distinct W).filter fun e => e ∈ B
  have hx := stamp_bound W Reg B h hm hn H he S K hk σ hs
    (fun e he hn => hd e he (fun hb => hn (Finset.mem_filter.mpr
      ⟨by rw [distinct_eq]; exact (Set.Finite.mem_toFinset _).mpr he,hb⟩)))
  have hl : (S.card:ℝ) ≤ R := by exact_mod_cast h.binary
  unfold cost
  linarith only [hx,hl]
end Route

end
end NewtonI.Words
