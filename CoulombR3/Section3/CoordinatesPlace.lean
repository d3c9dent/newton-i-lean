import CoulombR3.Section3.CoordinatesActual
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


open SimpleGraph Sync Reduction.Blocks PinMoment Replay
variable {P Q : GroupSystem n} {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration}
  {p p₁ : LocalTestParams} {A M v w b Y X δ σ : ℝ} {H : Full n}
  {D : Path (duration P Q) (Op (State n))} {k i j : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z : Finset (Sym2 H.verts)} {l : List (Move H.verts)}
  {a₀ b₀ : ℕ → ℝ}

variable {g : ℝ}
def Ordered (T : Twin P Q) (V : Set (Fin n)) (L : Layout V)
    (E : Finset (Sym2 V)) (Y X : ℝ) :=
  L.Bound T.ha (T.base E) Y ∧ Real.exp (-X) ≤ |(L.matrix T.ha (T.base E)).det|

lemma Ordered.reg (h : Ordered T H.verts L J Y X) :
    (L.matrix T.ha (T.base J)).det ≠ 0 := abs_pos.mp ((Real.exp_pos _).trans_le h.2)

lemma Ordered.mono {u v : ℝ} (h : Ordered T H.verts L J Y X) (b : Y ≤ u) (q : X ≤ v) :
    Ordered T H.verts L J u v :=
  ⟨h.1.mono b, (Real.exp_le_exp.mpr (neg_le_neg q)).trans h.2⟩

lemma place {P₀ η Y' : ℝ} (old : Ordered T H.verts L J Y X) (fit : L.Fits (duration P Q))
    (dis : Disjoint E J) (cost : Room Y Y' P₀ η δ)
    (bill : ∀ r ∈ Icc (0:ℝ) 1, (L.matrix T.ha (stage (T.base J) (boost (T.pile E)) r)).det ≠ 0 →
      ∀ Z : ℝ, L.Bound T.ha (stage (T.base J) (boost (T.pile E)) r) Z →
        L.Cost T.ha (stage (T.base J) (boost (T.pile E)) r) (T.pile E) P₀ η Z) :
    Ordered T H.verts L (E ∪ J) Y' (δ + X) := by
  obtain ⟨_,b,h⟩ := cost.use fit old.1 old.reg (T.pile_acc E) bill
  unfold Ordered
  rw [Finset.union_comm,T.extend J E dis.symm,neg_add,Real.exp_add]
  exact ⟨b,(mul_le_mul_of_nonneg_left old.2 (Real.exp_pos _).le).trans h⟩

lemma one {P₀ η Y' : ℝ} (old : Ordered T H.verts L J Y X) (fit : L.Fits (duration P Q))
    (dis : Disjoint {e} J) (cost : Room Y Y' P₀ η δ)
    (bill : ∀ r ∈ Icc (0:ℝ) 1, (L.matrix T.ha (stage (T.base J) (boost (T.term e)) r)).det ≠ 0 →
      ∀ Z : ℝ, L.Bound T.ha (stage (T.base J) (boost (T.term e)) r) Z →
        L.Cost T.ha (stage (T.base J) (boost (T.term e)) r) (T.term e) P₀ η Z) :
    Ordered T H.verts L ({e} ∪ J) Y' (δ + X) := by
  apply place old fit dis cost
  rwa [Twin.pile,Finset.sum_singleton]

lemma prescribed (est : Measured B U p₁ p A M v w b H T.size T.l.one T.r.one k S t)
    (mem : e ∈ edges H.coe) (h : ((edge H T.size T.l.one e).dStar B.Tbar).real univ ≤ P.N^(-p.a/2))
    (h' : ((edge H T.size T.r.one e).dStar B.Tbar).real univ ≤ Q.N^(-p.a/2))
    (old : Ordered T H.verts L J Y X) (fit : L.Fits (duration P Q))
    (dis : e ∉ J) (cost : Room Y (2*Y) 0 (extra p.a n) δ) :
    Ordered T H.verts L ({e} ∪ J) (2*Y) (δ+X) :=
  one old fit (Finset.disjoint_singleton_left.mpr dis) cost
    (fun _ _ _ _ y => Twin.prescribed_bill est (embedded mem) y h h')

end
end CoulombR3.Section3.Coordinates
