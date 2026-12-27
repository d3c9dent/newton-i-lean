import CoulombR3.Section3.CoordinatesRange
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

lemma edge_test :
    let a := w.lo 0 0
    let b := w.hi 0 0
    0 < a ∧ a < b ∧ b < w.ζ := by
  intro a b
  obtain ⟨x,y,_⟩ := fine_bounds w.ha (levels_pos w.ha w.p.hnu_pos w.g 0) w.g 0
  refine ⟨x,y,?_⟩
  have eq : b = w.p.nu/10^8 := by
    change wide w.g w.α (w.ν 0) 0 = _
    rw [w.start]
    unfold wide
    rfl
  linarith [w.hz,w.p.hnu_lt,w.p.hlam_pos]

lemma Clean.test (s : w.Clean B A (labels hn hc)) (p : w.Prefixes B A P) (ha : 0 < A) :
    let a := w.lo 0 0
    let b := w.hi 0 0
    let f := labels hn hc
    ¬ Test (· < ·) ⊤ (qtime B A f) (total B A f) (size w.g b) ((n:ℝ)^(-a))
      ((n:ℝ)^b) ((n:ℝ)^(-2*a)) := by
  intro a b f
  have sz := (physical p.first).size
  have np : 3 ≤ P.N := by rw [sz]; exact_mod_cast hn
  have mass : (fun e => Pins.weight B A (f e)) = total B A f :=
    funext fun e => omega_weight p.first np ha (f e)
  rw [← mass,← sz,neg_mul]
  exact s 0 (Nat.zero_le _) 0 w.active

def ExteriorOK (w : Range) (B : ExtendedBackground) (ε D Z A : ℝ) (n : ℕ) :=
  ∀ {P Q : GroupSystem n} (T : Twin P Q) (H : Full n),
    w.Prefixes B A P → w.Prefixes B A Q →
    let f := labels T.size T.l.one
    let h := labels T.size T.r.one
    w.Clean B A f → w.Clean B A h →
    w.Selected B A ε D Z H f → w.Selected B A ε D Z H h →
    Pins.actualF f w.ν = Pins.actualF h w.ν →
    ∃ r : Exterior.Rules (Fin n), r.H = H ∧ Control r T (feed w.α w.σ n)

theorem exterior_ok (B : ExtendedBackground) (e : w.Tiny ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 →
    ∀ᶠ A : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, w.ExteriorOK B ε D Z A n := by
  obtain ⟨ha,hab,hb⟩ := edge_test (w:=w)
  filter_upwards [Exterior.outside B w.p w.hk w.hd w.hd' w.hu ha hab hb w.hu' w.hβ
    w.hβγ w.hγ w.hC w.hc w.hz w.ha e.1 e.2.2 w.ar] with Z h
  intro D dp du
  obtain ⟨u,up,q⟩ := h D dp du
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds up)] with A ap au
  filter_upwards [q A ap (le_of_lt au)] with n o
  intro P Q T H p r f g cl cr sl sr same
  have rr : Exterior.Selected w.K w.g w.R w.δ w.α ε w.ζ D Z n (Pins.actualF f w.ν)
      H (total B A g) (stamps B A g) := by rw [same]; exact sr
  have ok := o T.size P Q p.first r.first _ H sl rr (cl.test p ap) (cr.test r ap)
  exact ⟨_,rfl,control ok ((min_le_left ..).trans ((prefix_info p.first).2.2.2.trans B.hT_le_one))⟩

end Range

end
end CoulombR3.Section3.Coordinates
