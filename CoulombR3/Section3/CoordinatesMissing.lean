import CoulombR3.Section3.CoordinatesBoundary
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


open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
variable {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration} {p₁ p : LocalTestParams}
  {A M v w b Y X : ℝ} {H : Full n} {k : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {D : Path (duration P Q) (Op (State n))} {e : Sym2 H.verts}

variable {F : Finset (Sym2 (Fin n))} {Z ζ α ε c d ρ r : ℝ} {g R K : ℕ}
  {J S₀ U₀ : Finset (Sym2 H.verts)}

def holeFee (A ε α N : ℝ) := 32*A*Real.log N*N^(2*ε-α)

theorem holes_bill (l : Sparse H A ε α T.size T.l.one) (q : Sparse H A ε α T.size T.r.one)
    (y : L.Bound T.ha D Y) : L.Cost T.ha D (T.pile (holes H)) 0 (holeFee A ε α n) Y := by
  let f (e : Sym2 H.verts) := amount (edge H T.size T.l.one e) (common P Q)
  let g (e : Sym2 H.verts) := amount (edge H T.size T.r.one e) (common P Q)
  let fee (e : Sym2 H.verts) := 4*(2*(f e+g e))
  have single : ∀ e ∈ holes H, L.Cost T.ha D (T.term e) 0 (fee e) Y := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [T.term_mk]
      exact y.weak i j (T.dominates _ _ (holes_iff.mp he).1)
        (T.copies.charge_le (edge H T.size T.l.one s(i,j)) (edge H T.size T.r.one s(i,j))
          measurableSet_Icc (Subset.refl _))
  refine (Layout.Cost.sum (holes H) T.term (fun _ => 0) fee single).mono (by simp) ?_ y.1
  have h : (∑ e ∈ holes H, f e) + (∑ e ∈ holes H, g e) ≤ _ :=
    add_le_add (l _ (left (Q:=Q))) (q _ (right (P:=P)))
  unfold fee holeFee
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib]
  linarith

lemma embedded (h : e ∈ edges H.coe) : embedEdge H e ∈ H.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ i j => exact edges_iff.mp h

lemma match_exclusive (lane : Lane P B U p A d M) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (mem : J ⊆ edges H.coe) (m : ∀ e ∈ J, matched B U p (edge H hn hc e)) :
    Exclusive J := by
  have spec (i : H.verts) (e) (h : e ∈ J) (a : i ∈ e) :
      s((edge H hn hc e).left,(edge H hn hc e).right) = embedEdge H e ∧
      (i.val = (edge H hn hc e).left ∨ i.val = (edge H hn hc e).right) := by
    have nd : ¬(embedEdge H e).IsDiag := by
      induction e using Sym2.inductionOn with
      | _ i j => exact (Sym2.mk_isDiag_iff).not.mpr (Twin.distinct (embedded (mem h)))
    have eq := labels_spec hn hc (embedEdge H e) nd
    refine ⟨eq,Sym2.mem_iff.mp ?_⟩
    rw [show s((edge H hn hc e).left,(edge H hn hc e).right) = _ from eq]
    exact Sym2.mem_map.mpr ⟨i,a,rfl⟩
  intro i e h a f j b
  obtain ⟨eq,x⟩ := spec i e h a
  obtain ⟨eq',y⟩ := spec i f j b
  by_contra ne
  apply lane.matching _ (m _ h) _ (m _ j)
  refine ⟨fun u => ne (embed_inj H (by rw [← eq,← eq',u])),?_⟩
  rcases x with x|x <;> rcases y with y|y <;> grind

end
end CoulombR3.Section3.Coordinates
