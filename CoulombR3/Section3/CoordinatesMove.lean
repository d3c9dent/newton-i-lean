import CoulombR3.Section3.CoordinatesPlace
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

variable {g : ℝ} {s : Move H.verts}
variable (est : Measured B U p₁ p A M v (a₀ i) (b₀ i) H T.size T.l.one T.r.one k S t)
    (wire : Wires T v H F R L t) (o : L.Rooted R d) (fit : L.Fits (duration P Q))
    (budget : Slot A (a₀ i) (b₀ i) (p₁.chi/5) g n δ)
    (lft : Check L R (rates B A a₀ b₀ H F T.size T.l.one k) i Z s)
    (rgt : Check L R (rates B A a₀ b₀ H F T.size T.r.one k) i Z s)
    (cl : ∀ e r, s = Move.ordinary e r → Agree L r)
    (time : ∀ X, s = Move.group X → ∀ e ∈ X, ∀ E, loopSet H.coe E → e ∈ E →
      spine F E e → synchronized H S E e)
    (cnt : (s.edges.card:ℝ) ≤ g) (mem : s.edges ⊆ edges H.coe)
    (dz : Disjoint (edges R) Z) (dis : Disjoint s.edges (edges R ∪ Z))
    (old : Ordered T H.verts L (edges R ∪ Z) (start (a₀ i) n) X)
include est wire o fit budget lft rgt cl time cnt mem dz dis old

theorem place_move :
    Ordered T H.verts L (s.edges ∪ (edges R ∪ Z)) (finish (b₀ i) n) (δ+X) := by
  cases s with
  | weak e =>
    have h := embedded (mem (show e ∈ (Move.weak e).edges from Finset.mem_singleton_self _))
    exact one (e:=e) old fit dis budget.low (fun _ _ _ _ y => Twin.weak_bill est h y lft rgt)
  | ordinary e r =>
    have h := embedded (mem (show e ∈ (Move.ordinary e r).edges from Finset.mem_singleton_self _))
    have c : Twin.Calm L T.ha (T.base (edges R ∪ Z)) e :=
      fun _ _ q => (lft.2 (cl _ _ rfl)).silent o fit dz old.reg q
    apply one (e:=e) old fit dis budget.ord
    intro u hu ok y z
    exact Twin.ordinary est h lft.1 rgt.1 c (T.base_dynamic _) old.1 fit old.reg
      (by rw [abs_of_nonneg hu.1]; exact hu.2) ok z
  | group E =>
    apply place (E:=E) old fit dis (budget.sync (E.card:ℝ) (by positivity) cnt)
    intro u _ ok y z
    exact group_bill est wire (time _ rfl) lft rgt fit ok ((T.base_dynamic _).stage _ _) z

end
end CoulombR3.Section3.Coordinates
