import CoulombR3.Section3.MomentShared
import CoulombR3.Section3.CoordinatesTwin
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

lemma distinct {i j : H.verts} (h : embedEdge H s(i,j) ∈ H.edgeSet) : i.val ≠ j.val :=
  (show (⊤ : SimpleGraph (Fin n)).Adj i j from H.edgeSet_subset h).ne

lemma weak (y : L.Bound T.ha D Y) (m : embedEdge H e ∈ H.edgeSet) {R : ℝ}
    (z : (∫ r in common P Q, T.K (embedEdge H e) r) ≤ R) :
    L.Cost T.ha D (T.term e) 0 (4*R) Y := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk]
    exact y.weak _ _ (T.dominates _ _ (distinct m)) z

def Listed (L : Layout H.verts) (t : Pins.Times n) (e : Sym2 H.verts) :=
  ∀ i j : H.verts, s(i,j) = e → L.Link i j (pin (t (embedEdge H e)))

lemma listed_bill (y : L.Bound T.ha D Y) (m : embedEdge H e ∈ H.edgeSet)
    (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0) (d : Dynamic D)
    (l : Listed L t e) {R : ℝ}
    (z : (∫ r in common P Q, |r-pin (t (embedEdge H e))| * T.K (embedEdge H e) r) ≤ R) :
    L.Cost T.ha D (T.term e) 0 (4*R) Y := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk]
    exact (l i j rfl).bill fit reg d y (T.dominates _ _ (distinct m)) z

variable (est : Measured B U p₁ p A M v w b H T.size T.l.one T.r.one k S t)
    (mem : embedEdge H e ∈ H.edgeSet) (y : L.Bound T.ha D Y)

include est mem y

theorem weak_bill
    (h : Pins.weight B A (edge H T.size T.l.one e) ≤ P.N^(-w))
    (h' : Pins.weight B A (edge H T.size T.r.one e) ≤ Q.N^(-w)) :
    L.Cost T.ha D (T.term e) 0 (4*(4*A*Real.log n*(n:ℝ)^(-w))) Y :=
  weak y mem ((est.deleted _ mem).1 h h')

theorem prescribed_bill
    (h : ((edge H T.size T.l.one e).dStar B.Tbar).real univ ≤ P.N^(-p.a/2))
    (h' : ((edge H T.size T.r.one e).dStar B.Tbar).real univ ≤ Q.N^(-p.a/2)) :
    L.Cost T.ha D (T.term e) 0 (4*(4*(n:ℝ)^(-p.a/2))) Y :=
  weak y mem ((est.deleted _ mem).2.2 h h')

variable (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0) (d : Dynamic D)
include fit reg d

theorem off_bill (vis : -1 ≤ t (embedEdge H e)) (l : Listed L t e)
    (h : P.N^(-(1/3:ℝ)+v) < (edge H T.size T.l.one e).initialScale)
    (h' : Q.N^(-(1/3:ℝ)+v) < (edge H T.size T.r.one e).initialScale)
    (n₁ : ¬matched B U p (edge H T.size T.l.one e))
    (n₂ : ¬matched B U p (edge H T.size T.r.one e)) :
    L.Cost T.ha D (T.term e) 0 (4*(n:ℝ)^(-p.chi/2)) Y :=
  listed_bill y mem fit reg d l
    ((est.forest _ mem vis h h' (iff_of_false n₁ n₂)).1 n₁)

omit mem in
theorem chord_bill {C : Finset (Sym2 H.verts)} (l : ∀ i ∈ C.erase e, Listed L t i)
    (c : Chord B A w H T.size T.l.one C e) (c' : Chord B A w H T.size T.r.one C e)
    (sz : C.card ≤ k) (s : synchronized H S C e) :
    L.Cost T.ha D (T.term e) 0 (4*(n:ℝ)^(-3*w/2)) Y := by
  have z := (est.chord C e c c' sz s).2
  clear est
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [T.term_mk]
    exact Layout.LoopBill c.loop c.mem (τ:=fun f => pin (t (embedEdge H f)))
      (fun x y h => l _ h x y rfl) fit reg d y (T.dominates _ _ (distinct (c.inside c.mem))) z

end Twin

end
end CoulombR3.Section3.Coordinates
