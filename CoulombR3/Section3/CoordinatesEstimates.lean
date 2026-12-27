import CoulombR3.Section3.CoordinatesPartial
import CoulombR3.Section3.MomentOverride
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

def Moments (w : Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (M d A : ℝ) (k n i : ℕ) :=
  ∀ {P Q : GroupSystem n} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
    (H : Full n) (t : Pins.Times n) (S : Set (Sym2 (Fin n))),
    w.Prefixes B A P → w.Prefixes B A Q →
    Extension w B U M d A k i t S H (labels hn hc) →
    Extension w B U M d A k i t S H (labels hn hc') →
    ∀ j < w.J, Measured B U w.p (w.q i) A M (w.ν (i+1)) (w.lo i j) (w.hi i j)
      H hn hc hc' k S t

theorem moments (e : w.Tiny ε) (hm : w.Clocks B U M) (s : Pins.Slots w.g w.ν d)
    (ap : 0 < A) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ w.g, w.Moments B U M d A k n i := by
  apply (Filter.eventually_all_finite (Set.finite_Iic w.g)).mpr
  intro i hi
  let J := powers e i hi
  let p := w.q i
  have hd : d < J.ν' := s.d_lt (Nat.succ_le_succ hi)
  obtain ⟨K,hk,al⟩ := align B U p ap
  have atJ (j : Fin w.J) := sync_budget U p k hk ap J.hν_pos hd
    (stage_gaps J j).1 (stage_gaps J j).2
  have sy := (Filter.eventually_all_finite (Set.finite_univ (α:=Fin w.J))).mpr (fun j _ => atJ j)
  filter_upwards [window hm ap s k,al,PinMoment.ordinary B w.p w.hβ w.hβγ w.hγ w.hC w.hc ap,
    tendsto_natCast_atTop_atTop.eventually sy,gate U p] with n z av ord sj gt
  intro P Q hn hc hc' H t S x y l r j hj
  obtain ⟨L⟩ := z.lane P x i hi
  obtain ⟨R⟩ := z.lane Q y i hi
  have bd : J.b ⟨j,hj⟩ < 1/10 := by
    have a₀ : J.b ⟨j,hj⟩ < p.chi/10000 := J.b_lt_chi_div _
    have u := p.chi_le_ten_neg4
    norm_num at u
    linarith
  obtain ⟨l₀,l,pl,el⟩ := l
  obtain ⟨r₀,r,pr,er⟩ := r
  obtain ⟨x₁,rx,ex⟩ := l.read L
  obtain ⟨x₂,ry,ey⟩ := r.read R
  refine switched L R hm.one (av L) (av R) (sj ⟨j,hj⟩ trivial) J.hν_lt.le
    (ord P Q x.first y.first) bd rx ry (ex.trans pl) (ey.trans pr) gt ?_ ?_
    (fun j h a => (l.gap j h).resolve_left a.not_ge)
    (fun j h a => (r.gap j h).resolve_left a.not_ge)
  · intro j h a
    rw [←el j h a]
    exact (l.relaxed L j h).imp_right fun x => x.2
  · intro j h a
    rw [←er j h a]
    exact (r.relaxed R j h).imp_right fun x => x.2

end Range

end
end CoulombR3.Section3.Coordinates
