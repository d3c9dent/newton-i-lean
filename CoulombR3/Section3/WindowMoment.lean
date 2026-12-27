import CoulombR3.Section3.WindowForest
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}

open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : ExtendedBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o v y : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g

variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}


variable {D₀' I₀ : Full n} {S₀ : Finset (Sym2 (Fin n))} {E : Finset (Sym2 J.verts)}
  {e₀ f₀ : Sym2 (Fin n)} {a₁ b₁ F : ℝ}
  {w₀ : Sym2 (Fin n) → ℝ} {q₀ : Sym2 (Fin n) → ℝ → ℝ}

variable {D₁ : Full n} {j₁ : ℕ}

variable (num : Numbers r θ η) (ix : Indices r b₀ θ k i j) (et : 0 < η)
    (occ : Occurrence r B A b₀ η (r.lo i j) (r.hi i j) k hn hc I₀ D₁ S₀)
    (vc : a.Compatible B U A ε D₀ Z b₀ k hn hc)

variable (run : Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)
    (pb : lim r.g k η ≤ b) (pr : FirstEquality.Prepared r B A D₀ Z M₀ hn hc)
    (pres : Pressure U P B A) (lic : Licensed r U P B A)
    (sample : Sample n (minR r B) (sizeR r B) B.T B.Tbar A)
    (bd : TreeVolume.Bounded r B A n) (ok : Scale r B A P)
    (fl : trials r ≤ (n:ℝ)^θ)
    (en : allFees r B data.field A (trials r) (VelocityTest.limit r k η) n ≤ power n θ)

variable (cl : r.Clocks B U bM) (fk : K ≠ ⊤)
    (seq : ∀ᶠ n : ℕ in atTop, Equipped r B U bM ε d Z D₀ A b₀ η θ C k b n K data)

variable {e f : LocalEdge P} {F₁ : PulseProfile P e.left e.right}
  {h : Mount a} {Y : Full n} {l' : ℕ} {s' t' Q D₂ : ℝ}

open PrefixMass
variable {p : LocalTestParams} (tr : Stop.Track B A P) {s₁ s₂ : ℝ}
variable (hit : Hit B U p A s₁ s₂ e F₁) {E₀ : Set ℝ}
variable (duo : Duo r B A b₀ η k hn hc e f I₀ Y)
    (pair : Duo r B A b₀ η k hn hc e f I₀ (a.J.map H.hom))
    (rk : graphNullity (a.J.map H.hom).coe = 0)
    (ii : i ≤ r.g+1)

def band (n : ℕ) (p : LocalTestParams) := (n:ℝ)^(-p.nu)
lemma band_pos (pn : 0 < (n:ℝ)) (p : LocalTestParams) : 0 < band n p :=
  Real.rpow_pos_of_pos pn _

lemma near_width (p : LocalTestParams) (bM : ℝ) :
    ∀ᶠ n : ℕ in atTop, bM*(n:ℝ)^(-3*p.nu+3*p.chi) ≤ band n p := by
  apply (Anchor.pay (a:=-3*p.nu+3*p.chi) (b:=-p.nu)
    (by unfold LocalTestParams.chi;linarith [p.hnu_pos]) bM).mono
  exact fun _ v => v.le

include hit in
lemma close (near : |s - F₁.tau| ≤ bM*F₁.h) (hm : 1 ≤ bM)
    (bd : bM*(n:ℝ)^(-3*p.nu+3*p.chi) ≤ band n p) (m : t ∈ Icc s₁ s₂) :
    |t-s| ≤ 3 * band n p := by
  have u := near.trans ((mul_le_mul_of_nonneg_left hit.width (zero_le_one.trans hm)).trans bd)
  rw [abs_sub_comm] at u
  have q : |t-F₁.tau| ≤ 2 * band n p := hit.near t m
  linarith [abs_sub_le t F₁.tau s]

include tr in
lemma tail_moment (f : LocalEdge P) (sep : ∀ t ∈ Icc s₁ s₂, band n p ≤ |t-s|) :
    band n p * (f.dStar B.Tbar).real (slice s₁ s₂) ≤ PinMoment.first f (Icc 0 P.t₁) s := by
  unfold slice
  rw [←Dend f _ tr.nn,D_local _ _ tr.zero _ measurableSet_Icc]
  have eq : f.localD (Icc s₁ s₂) = PinMoment.amount f (Icc s₁ s₂ ∩ Icc 0 P.t₁) := by
    unfold LocalEdge.localD GroupSystem.D_int PinMoment.amount cubic
    rw [←integral_const_mul]
    simp only [mul_inv,Repeat.radius]
  rw [eq]
  refine le_trans ?_ (first_mono (D:=Icc s₁ s₂ ∩ Icc 0 P.t₁) tr.zero inter_subset_right (Subset.refl _))
  unfold PinMoment.first PinMoment.amount
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((cubic_int f tr.zero inter_subset_right).const_mul _)
    (first_int f tr.zero inter_subset_right _) (measurableSet_Icc.inter measurableSet_Icc)
    fun t ht => mul_le_mul_of_nonneg_right (sep t ht.1) (cubic_nonneg tr.zero ht.2)

include tr in
lemma recent_tail (tab : Pins.Timetable P B U r.base A d bM)
    (h : Pins.recent B U r.base f) (m : s ∈ Pins.recentBand B A f)
    (tiny : 2*(n:ℝ)^(-(3/100):ℝ) < band n p)
    (sep : ∀ t ∈ Icc s₁ s₂, band n p ≤ |t-s|) :
    (f.dStar B.Tbar).real (slice s₁ s₂) ≤ A*Real.log n*(n:ℝ)^(-(1/1000):ℝ) := by
  refine (D_bound tr f _).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg tr.pos.le (Real.log_nonneg tr.old)))
  let := (tab.law f).finite
  rw [←tr.size]
  refine (measureReal_mono ?_).trans (tab.span f h).2.1
  intro t ht
  change P.N^(-(3/100:ℝ)) < |t - Pins.location B A f|
  rw [←tr.size] at tiny
  by_contra! hh
  have z := sep t ht.1
  rw [abs_le] at hh
  rcases le_total s t with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at z
    linarith [m.1]
  rw [abs_of_nonpos (sub_nonpos.mpr l)] at z
  linarith [m.2]

end
end CoulombR3.Section3.WindowTest
