import CoulombR3.Section3.CoordinatesDelay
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
namespace Twin
variable {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration} {p₁ p : LocalTestParams}
  {A M v w b Y X : ℝ} {H : Full n} {k : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {D : Path (duration P Q) (Op (State n))} {e : Sym2 H.verts}

def Calm (L : Layout H.verts) (h : 0 ≤ duration P Q) (D : Path (duration P Q) (Op (State n)))
    (e : Sym2 H.verts) := ∀ i j, s(i,j) = e → L.Silent h D i j

theorem ordinary (est : Measured B U p₁ p A M v w b H T.size T.l.one T.r.one k S t)
    (mem : embedEdge H e ∈ H.edgeSet)
    (h : Pins.weight B A (edge H T.size T.l.one e) ≤ P.N^b)
    (h' : Pins.weight B A (edge H T.size T.r.one e) ≤ Q.N^b)
    (quiet : Calm L T.ha D e) (d : Dynamic D) (old : L.Bound T.ha D X)
    (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    {r : ℝ} (hr : |r| ≤ 1) (ok : (L.matrix T.ha (stage D (boost (T.term e)) r)).det ≠ 0)
    (y : L.Bound T.ha (stage D (boost (T.term e)) r) Y) :
    let K := 4*A*Real.log n*(n:ℝ)^b
    let m := 2*(n:ℝ)^(-(p₁.chi/5))
    L.Cost T.ha (stage D (boost (T.term e)) r) (T.term e) (4*X*K) (32*X*K*m) Y := by
  intro K m
  obtain ⟨k₀,q⟩ := (est.deleted _ mem).2.1 h h'
  have p₀ := Real.rpow_pos_of_pos T.l.positive (-(p₁.chi/5))
  unfold regularAt Repeat.cost iInf at q
  obtain ⟨_,⟨c,rfl⟩,m₀⟩ := exists_lt_of_csInf_lt (range_nonempty _)
    (q.trans_lt (show (n:ℝ)^(-(p₁.chi/5)) < m by unfold m; linarith))
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk] at y ok ⊢
    exact Layout.ordinary_bill (quiet i j rfl) d old fit reg hr ok y (T.dominates _ _ (distinct mem))
      k₀ (c:=c) m₀.le (by unfold m; positivity)
end Twin

end
end CoulombR3.Section3.Coordinates
