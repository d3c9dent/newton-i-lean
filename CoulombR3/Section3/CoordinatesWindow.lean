import CoulombR3.Section3.CoordinatesAlong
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

structure Clocks (w : Range) (B : ExtendedBackground) (u : Pins.Calibration) (M : ℝ) : Prop where
  avail : u.available B w.β
  one : 1 ≤ M
  table : ∀ {A d : ℝ}, 0 < A → 0 < d → d < w.base.nu →
    ∀ᶠ n : ℕ in atTop, ∀ (P : GroupSystem n), w.Prefixes B A P →
    Pins.Timetable P B u w.base A d M

theorem clocks (w : Range) (B : ExtendedBackground) :
    ∃ U M, w.Clocks B U M := by
  obtain ⟨u,a⟩ := Pins.Calibration.exists_available B w.β
  obtain ⟨M,hm,t⟩ := Pins.timetable w.hβ w.hβγ w.hγ a
  refine ⟨u,M,a,hm,?_⟩
  intro A d ap dp du
  obtain ⟨_,_,_,_,r⟩ := t w.base w.hC ap w.hc dp du
  filter_upwards [r] with n v P h
  exact (v P (h _ le_rfl)).1

structure Window (w : Range) (B : ExtendedBackground) (u : Pins.Calibration)
    (M A d : ℝ) (k n : ℕ) : Prop where
  lane : ∀ P : GroupSystem n, w.Prefixes B A P → ∀ i ≤ w.g, Nonempty (Lane P B u (w.q i) A d M)
  both : ∀ P Q : GroupSystem n, w.Prefixes B A P → w.Prefixes B A Q →
    BothTimes B u w.p w.ha w.g k A d M P Q

theorem window (hm : w.Clocks B U M) (ap : 0 < A) (s : Pins.Slots w.g w.ν d) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, w.Window B U M A d k n := by
  obtain ⟨X,Y,_,_,ls⟩ := Pins.listed w.ha w.p w.g w.hβ w.hβγ w.hγ w.hC ap w.hc hm.avail
  have bd (i : ℕ) (hi : i ∈ Iic w.g) :
      ∀ᶠ N : ℝ in atTop, Budget (w.q i) U A d M N := by
    apply budget U ap hm.one s.1
    exact s.2.1.trans_le (div_le_div_of_nonneg_right
      (w.mono.antitone (le_trans hi (Nat.le_succ _))) (by norm_num))
  have all := (Filter.eventually_all_finite (Set.finite_Iic w.g)).mpr bd
  filter_upwards [ls,hm.table ap s.1 (s.d_lt le_rfl),tendsto_natCast_atTop_atTop.eventually all,
    from_goodtimes w.ha w.p w.g k w.hβ w.hβγ w.hγ w.hC ap w.hc hm.avail hm.one s]
    with n l tt a m
  refine ⟨?_,fun P Q p q => m P Q p q (tt P p) (tt Q q)⟩
  intro P p i hi
  obtain ⟨x,y,z⟩ := l P p i (hi.trans (Nat.le_succ _))
  exact ⟨w.base,rfl,tt P p,by rw [(tt P p).size]; exact a i hi,X i,Y i,x,y,z⟩

structure Margin (e : w.Tiny ε) (U : Pins.Calibration) (M D A : ℝ) (n i : ℕ)
    (hi : i ≤ w.g) : Prop where
  start : Bands (powers e i hi) (w.q i) A w.σ (2*w.g:ℕ) n (toll w.J)
  stop : Room ((n:ℝ)^((w.q i).chi/1000)) ((n:ℝ)^((w.q i).chi/500)) (flat (C₀ U M))
    (lateFee (w.q i) (C₀ U M) w.α w.σ A ε (100*D) n) (toll w.J)

theorem margins (e : w.Tiny ε) (hm : 1 ≤ M) (ap : 0 < A) (dp : 0 < D) (U : Pins.Calibration) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (w.g+1), Margin e U M D A n i (Nat.le_of_lt_succ i.isLt) := by
  rw [Filter.eventually_all]
  intro i
  have hi := Nat.le_of_lt_succ i.isLt
  have h := w.limit i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (bands (powers e i hi)
      w.active (p:=w.q i) rfl (h.trans (min_le_right ..)) ap.le (toll_pos w.J)
      (Nat.cast_nonneg (2*w.g))),
    tendsto_natCast_atTop_atTop.eventually (final_room (C₀_nn U hm) h
      (by linarith [e.1,e.2.2,min_le_left w.α w.σ] : 2*ε ≤ w.α/2)
      ap.le (by positivity : 0 ≤ 100*D) (toll_pos w.J))] with n a b
  exact ⟨a,b⟩

end Range

end
end CoulombR3.Section3.Coordinates
