import CoulombR3.Section3.CoordinatesSplit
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

variable {O : Finset (Sym2 H.verts)}

def finalFee (p : LocalTestParams) (C ρ A ε α N m : ℝ) :=
  m * (nearFee p C ρ N + thin p N) + holeFee A ε α N + ρ

lemma holes_out (h : J ⊆ edges H.coe) : Disjoint J (holes H) := by
  exact Finset.disjoint_left.mpr (fun _ j q => (Finset.mem_sdiff.mp q).2 (h j))

lemma last_eq (T : Twin P Q) (h : Disjoint S₀ J) (eq : S₀ ∪ J = edges H.coe) :
    lastStage T S₀ (J ∪ holes H) 1 = T.whole := by
  have u : S₀ ∪ (J ∪ holes H) = edges (⊤ : SimpleGraph H.verts) := by
    rw [← Finset.union_assoc,eq,holes]
    have l : edges H.coe ⊆ edges (⊤ : SimpleGraph H.verts) := by
      intro e he
      exact edges_iff.mpr (SimpleGraph.edgeSet_mono (le_top (a:=H.coe)) (edges_iff.mp he))
    exact Finset.union_sdiff_of_subset l
  have v : Disjoint S₀ (J ∪ holes H) :=
    Finset.disjoint_union_right.mpr ⟨h,holes_out (by rw [← eq]; exact Finset.subset_union_left)⟩
  rw [T.full_eq H.verts,← u,T.extend _ _ v,lastStage,lastForce,stage,one_smul,add_boost,add_assoc]

variable {R' : Exterior.Rules (Fin n)}

lemma Control.connected (l : Control R' T ρ) (rh : R'.H = H)
    (h : ExternalRows T H.verts D) (y : L.Bound T.ha D Y) :
    L.Cost T.ha D (T.feedback H.verts) 0 ρ Y := by
  subst H
  exact l.bill h y

variable (est : Measured B U p₁ p A M v w b H T.size T.l.one T.r.one k S t)
    (np : Nonpair T B U p v H L t J) (lane : Lane P B U p A d M) (hm : 1 ≤ M)
    (fit : L.Fits (duration P Q))
include est np lane hm fit

theorem final_bill (fb : Control R' T ρ) (rh : R'.H = H)
    (l : Sparse H A ε α T.size T.l.one) (q : Sparse H A ε α T.size T.r.one)
    (dis : Disjoint S₀ J) {m : ℝ} (hN : (J.card:ℝ) ≤ m) (hr : |r| ≤ 1)
    (reg : (L.matrix T.ha (lastStage T S₀ (J ∪ holes H) r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S₀ (J ∪ holes H) r) Y) :
    L.Cost T.ha (lastStage T S₀ (J ∪ holes H) r) (lastForce T (J ∪ holes H))
      (flat (C₀ U M)) (finalFee p (C₀ U M) ρ A ε α n m) Y := by
  have e := fb.connected rh ((external_base T S₀).stage (lastForce T (J ∪ holes H)) r) y
  have z := nonpair_bill est np lane hm fit fb.short hr dis Finset.subset_union_left
    reg y fb.nonneg e hN
  rw [lastForce,T.pile_union _ _ (holes_out np.mem)]
  simpa only [add_zero,finalFee] using (z.add (holes_bill l q y)).add e

end
end CoulombR3.Section3.Coordinates
