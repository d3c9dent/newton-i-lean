import CoulombR3.Section3.CoordinatesFixed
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


open SimpleGraph Sync PinMoment Exterior Repeat
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n}
  {K g R : ℕ} {α ε δ ζ d Z A β γ C c : ℝ} {ν : ℕ → ℝ}
  {B : ExtendedBackground} {p : LocalTestParams} {f : Sym2 (Fin n) → LocalEdge P}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}

theorem complete (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) (hz : 2*ε < ζ) (es : ε < 1/10) :
    let g := firstRank (K:=K) (le_trans (by decide : 1 ≤ 10) hk) δ (-30)
    let R := firstRank (K:=K) (le_trans (by decide : 1 ≤ 10) hk) δ (-64)
    α*(R:ℝ) < 1 → ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop,
    ∀ {P : GroupSystem n} {B : ExtendedBackground} {p : LocalTestParams} {A β γ C c : ℝ}
      {ν : ℕ → ℝ} {u : Pins.Calibration} {d₀ M : ℝ} (hn : 3 ≤ n)
      (hp : Prefix B p β γ C A c P), Lane P B u p A d₀ M → ν 0 = p.nu →
    ∀ H : Full n,
    let f := labels hn (prefix_info hp).1
    ChosenGraph B A K g R δ α ε ζ d Z ν H f → Complete H (Pins.actualF f ν) := by
  intro g R ar
  filter_upwards [boundary_paper29 hk hd hu ha he ar] with Z q
  intro d dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (q d dp)] with n h
  intro P B p A β γ C c ν u d₀ M hn hp L eq H f sel
  have nn : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 1 < (n:ℝ) := by linarith
  obtain ⟨a,b,l⟩ := physical_weights hp nn L.table.pos f
  obtain ⟨_,J,rfl,pos,rk,sz,budget⟩ := sel
  obtain ⟨_,hit⟩ := h (Pins.actualF f ν) (Real.rpow_pos_of_pos (by linarith) ζ)
    (total B A f) a (stamps B A f) b l J pos rk sz budget
  intro e he inc
  by_contra missing
  have m := hit e (touch (Finset.mem_filter.mp he).2.1 missing inc)
  have high : (n:ℝ)^(2*ε) < total B A f e := by
    have x := (Finset.mem_filter.mp he).2.2
    unfold Pins.upper at x
    rw [eq] at x
    have v := (L.tests.fusion (f e) x).2.1
    have l := p.hlam_lt
    norm_num at l
    rw [← L.table.size]
    rw [omega_weight hp L.table.large L.table.pos] at v
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt
      (by linarith [L.table.large]) (by linarith [p.hnu_lt] : 2*ε < 1/3-5*p.nu)) v
  by_cases i : ∀ x ∈ e, x ∈ J.1.sub.verts
  · exact (not_lt_of_ge (m.1 i)) ((Real.rpow_lt_rpow_of_exponent_lt np
      (by linarith : 2*ε-α < 2*ε)).trans (lt_min high (Real.rpow_lt_rpow_of_exponent_lt np hz)))
  exact high.not_ge (m.2 i)

end
end CoulombR3.Section3.Coordinates
