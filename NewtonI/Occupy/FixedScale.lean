import NewtonI.Occupy.Paper

/-!
# Pair kernels with fixed comparison constants

A test may use any fixed distortion K ≥ 1. The coefficient of the resulting
kernel and speed bounds is independent of the particle count. This also
allows the factor two from a dyadic upper endpoint in the first range.
-/
open Set MeasureTheory Function Filter
open scoped Classical Topology ENNReal Sym2
namespace NewtonI.TwoChords.Residence.Fixed
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
open NewtonI.Spread (Short)
open NewtonI.Anchor (wallet mu₀ mu_gap iota)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (base thick thin)
open CoulombR3.Section3.Coordinates.Replay

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 88000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {bg : Physical.Background}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {s t p q Q D K C b δ μ err : ℝ} {X Y : ℝ → PhasePoint}
    {S : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}

/-- Every entry in this maximum is fixed before the particle count. -/
def size (bg : Physical.Background) (q : Settings) (K : ℝ) :=
  max 2 (max K (max (2 / bg.T) (max (2*((6+2*bg.H)*(2*bg.M)))
    (max (factor (distCost q.K bg.H bg.M)) (speedLimit q.K bg.M bg.H bg.E)))))

structure Bounds (P : Trial A) (K D : ℝ) : Prop where
  two : 2 ≤ D
  positive : 1 ≤ K
  test : K ≤ D
  time : 2/A.T ≤ D
  coeff : 2 * const A ≤ D
  kernel : factor P.Cdist ≤ D
  speed : P.Cvel ≤ D

lemma bounds {n : ℕ} (m : Matches bg A n) (h : 1 ≤ K) :
    Bounds P K (size bg P.q K) := by
  refine ⟨le_max_left ..,h,?_,?_,?_,?_,?_⟩ <;>
    simp [size,const,Trial.Cdist,Trial.Cvel,m.2.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1,le_max_iff]

lemma Bounds.one (d : Bounds P K D) : 1 ≤ D := one_le_two.trans d.two
lemma Bounds.pos (d : Bounds P K D) : 0 < D := zero_lt_one.trans_le d.one

structure Scale (bg : Physical.Background) (P : Trial A) (K μ D : ℝ) : Prop where
  room : Room bg P μ
  fixed : Bounds P K D
  fit : K ≤ wallet bg A.b ^ 6
  step : 2 * P.N^(1/2-iota) ≤ P.N^(1/2-2*mu₁)

/-- Numerical estimates hold simultaneously for the whole interval of μ. -/
lemma eventual (bg : Physical.Background) (he : 0 < err) (h : 1 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err he → P.Stopped →
      ∀ μ, mu₁ ≤ μ → μ ≤ mu₀ → Scale bg P K μ (size bg (qChoice bg err he) K) := by
  let q := qChoice bg err he
  let D := size bg q K
  have fits := settings_fits bg he (C1choice_pos bg)
  have grows := (tendsto_rpow_atTop (kappa_pos bg he)).comp tendsto_natCast_atTop_atTop
  have margin := (tendsto_rpow_atTop (show 0 < iota-2*mu₁ by norm_num [iota,mu₁])).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [Anchor.ready bg he,trace_eventual q bg.H bg.M bg.E fits,
    Occupation.light_eventual q fits,grows.eventually_ge_atTop D,
    margin.eventually_ge_atTop 2] with n r tr lt a b
  intro A m P v st μ l u
  have d : Bounds P K D := by
    rw [show D = size bg P.q K by rw [v]]
    exact bounds m h
  have wm := Anchor.wallet_mono bg A.b1
  have Dle : D ≤ wallet bg A.b := a.trans (le_trans (by rw [P.scale,v,m.1];exact le_rfl) wm)
  have trace : P.traceSize := by
    rw [Trial.traceSize,v,m.1,m.2.2.1,m.2.2.2.1,m.2.2.2.2.1]; exact tr
  have light : P.light := by rw [Trial.light,v,m.1];exact lt
  have bound : P.Cdist ≤ D := by
    have z := d.kernel
    unfold factor at z
    linarith only [z,P.dist_pos]
  refine ⟨⟨r m P v st,trace,light,⟨l,u⟩,d.time.trans Dle,?_,bound.trans Dle⟩,d,
    (d.test.trans Dle).trans (le_self_pow₀ (d.one.trans Dle) (by decide)),?_⟩
  · exact le_trans (by linarith only [d.coeff,d.pos] : const A ≤ D) Dle
  have z : 2 ≤ P.N^(iota-2*mu₁) := by
    change 2 ≤ (A.n:ℝ)^(iota-2*mu₁)
    rw [m.1]
    exact b
  refine (mul_le_mul_of_nonneg_right z (Real.rpow_nonneg P.nn.le _)).trans_eq ?_
  rw [← Real.rpow_add P.nn]
  congr 1
  ring

def ordinary (P : Trial A) (o : Option (Physical.Edge A.n)) (e : Physical.Edge A.n) :=
  ∀ g, o = some g → e.Adj g → P.G.w g ≤ 2 * P.N^(1/2-iota) ∨ Fast P e g

lemma isolate (R : Scale bg P K μ D) (field : Field bg P μ S o)
    (a : e.l ∈ S ∧ e.r ∈ S) (m : some e ≠ o) (ex : ordinary P o e) :
    TightEdge P e := by
  have w := field.edge _ (.inl a.1) m
  have v := R.room.beginning w
  have iso : P.G.isolated P.L e := by
    refine by_initial_shell fun f z => ?_
    by_cases y : some f = o
    · obtain ⟨u,hg⟩ := field.apex _ y.symm
      rcases ex _ y.symm z with h|h
      · exact h.trans (R.step.trans (by rwa [←u]))
      exact R.room.fast u hg h
    have t : f.l ∈ S ∨ f.r ∈ S := by
      rcases z.2 with (h|h)|(h|h)
      · exact .inl (h ▸ a.1)
      · exact .inr (h ▸ a.1)
      · exact .inl (h ▸ a.2)
      exact .inr (h ▸ a.2)
    exact (field.edge f t y).trans ((Real.rpow_le_rpow_of_exponent_le P.one
      (by linarith only [R.room.bound] : μ ≤ 1/2-2*μ)).trans v)
  exact ⟨⟨iso,R.room.calm w⟩,R.room.shallow w iso⟩

end
end NewtonI.TwoChords.Residence.Fixed
