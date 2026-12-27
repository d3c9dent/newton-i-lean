import CoulombR3.Section3.CoordinatesCircuit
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

def spine {I : Type} (F : SimpleGraph I) (E : Finset (Sym2 I)) (e : Sym2 I) :=
  ∀ f ∈ E, f ≠ e → f ∈ F.edgeSet

def rates (B : ExtendedBackground) (A : ℝ) (a₀ b₀ : ℕ → ℝ) (H : Full n) (F : SimpleGraph H.verts)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (k : ℕ) : Rates H.verts :=
  ⟨fun e => Pins.weight B A (edge H hn hc e),fun i => P.N^(-a₀ i),fun i => P.N^(b₀ i),
    fun i e => ∃ E, Chord B A (a₀ i) H hn hc E e ∧ spine F E e ∧ E.card ≤ k⟩

def Timed (H : Full n) (F : SimpleGraph H.verts) (l : List (Move H.verts))
    (S : Set (Sym2 (Fin n))) :=
  ∀ X, .group X ∈ l → ∀ e ∈ X, ∀ E, loopSet H.coe E → e ∈ E → spine F E e → synchronized H S E e

structure Wires (T : Twin P Q) (v : ℝ) (H : Full n) (F R : SimpleGraph H.verts)
    (L : Layout H.verts) (t : Pins.Times n) : Prop where
  ac : F.IsAcyclic
  low : ∀ e ∈ R.edgeSet, (edge H T.size T.l.one e).initialScale ≤ P.N^(-(1/3:ℝ)+v)
  listed : ∀ e ∈ F.edgeSet, e ∉ R.edgeSet → Twin.Listed L t e

theorem group_bill (est : Measured B U p₁ p A M v (a₀ i) (b₀ i) H T.size T.l.one T.r.one k S t)
    (wire : Wires T v H F R L t)
    (time : ∀ e ∈ E, ∀ E', loopSet H.coe E' → e ∈ E' → spine F E' e → synchronized H S E' e)
    (l : Check L R (rates B A a₀ b₀ H F T.size T.l.one k) i Z (.group E))
    (r : Check L R (rates B A a₀ b₀ H F T.size T.r.one k) i Z (.group E))
    (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    (dyn : Dynamic D) (y : L.Bound T.ha D Y) :
    L.Cost T.ha D (T.pile E) 0 (batch E.card (a₀ i) n) Y := by
  have single (e) (he : e ∈ E) :
      L.Cost T.ha D (T.term e) 0 (4*(n:ℝ)^(-3*a₀ i/2)) Y := by
    obtain ⟨C,c,f,h⟩ := l e he
    obtain ⟨C',c',f',_⟩ := r e he
    have eq : C = C' := circuit_unique wire.ac c.mem c.loop f c'.mem c'.loop f'
    subst C'
    have s := time e he C c.loop c.mem f
    have a := (est.chord C e c c' h s).1
    exact Twin.chord_bill est y fit reg dyn (fun q hq =>
      wire.listed q (f q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1)
        (fun u => (a q hq).1.not_ge (wire.low q u))) c c' h s
  simpa only [Twin.pile,batch,Finset.sum_const,nsmul_eq_mul,mul_zero] using
    Layout.Cost.sum E T.term (fun _ => 0) (fun _ => 4*(n:ℝ)^(-3*a₀ i/2)) single

end
end CoulombR3.Section3.Coordinates
