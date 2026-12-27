import CoulombR3.Section3.CoordinatesPaired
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


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
attribute [local irreducible] wide levels fine size

namespace Range
variable {w : Range} {ε : ℝ}

variable {c : Scene H} {e : w.Tiny ε}

def locus (w : Range) (B : ExtendedBackground) (U : Pins.Calibration) (M ε d Z D A : ℝ)
    (k b : ℕ) (c : Scene H) (y : State n) : Set (Phases H.verts) :=
  {x | ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = fill y x ∧ Data w B U M ε d Z D A k b c hn hc ∧ w.Account B A k c hn hc}

def Regular (L : Layout H.verts) (y : State n) (S : Set (Phases H.verts)) :=
  InjOn (L.measure y) S ∧
  ∀ x ∈ S, ContDiffAt ℝ ∞ (L.measure y) x ∧ 1/2 ≤ |(fderiv ℝ (L.measure y) x).det|

lemma copy_matrix {L : Layout H.verts} (T : Twin P Q) {x y : State n} {np : 0 < (n:ℝ)}
    (hx : x ∈ safe 0) (hy : y ∈ safe 0)
    (a : history P 0 = x) (b : history Q 0 = y) :
    L.matrix T.ha T.whole = L.matrix T.ha (coeff (duration P Q) np hx hy) := by
  subst x y
  rfl

theorem injective (u : Prepared e B U M d Z D A k b n)
    (moms : ∀ i ≤ w.g, w.Moments B U M d A k n i)
    (s : c.Legal w) (y : State n) :
    Regular (H:=H) c.L y (w.locus B U M ε d Z D A k b c y) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) u.large)
  apply c.L.linear_reduction hp
  · rintro x ⟨P,hn,hc,a,h,_⟩
    rw [← a]
    exact (physical h.phys.first).initial
  rintro x ⟨P,hn,hc,a,h,l⟩ x' ⟨Q,_,hc',a',h',r⟩ hx hx'
  have o : ∀ i ∉ H.verts, history P 0 i = history Q 0 i := by
    intro i hi
    rw [a,a',fill_out _ _ hi,fill_out _ _ hi]
  have T := h.pairing h'
  obtain ⟨fit,det⟩ := paid u h h' o s (moms c.slot h.valid) l r
  exact ⟨_,T.ha,fit,by rw [← copy_matrix (L:=c.L) T hx hx' a a']; exact det⟩

theorem uniform (e : w.Tiny ε) (hm : w.Clocks B U M) (s : Pins.Slots w.g w.ν d) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ (H : Full n) (c : Scene H),
    c.Legal w → ∀ y : State n,
      Regular (H:=H) c.L y (w.locus B U M ε d Z D A k b c y) := by
  filter_upwards [prepared e hm s] with Z z
  intro D dp du k b
  filter_upwards [self_mem_nhdsWithin,z D dp du k b] with A ap a
  filter_upwards [a,moments e hm s ap k] with n u h H c
  exact injective u h

end Range

end
end CoulombR3.Section3.Coordinates
