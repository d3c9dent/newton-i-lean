import CoulombR3.Section3.NearTheorem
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

def localList (r : Coordinates.Range) (B : ExtendedBackground) (U : Pins.Calibration)
    (A : ℝ) (n : ℕ) :=
  ∀ (P : GroupSystem n), r.Prefixes B A P → ∀ i ≤ r.g+1, ∃ D low,
    ∃ v : PhysicalLocalConclusion P B (r.q i) A U.ε D low, v.profile = U.peak B

include cl in
lemma list_ready (ap : 0 < A) : ∀ᶠ n in atTop, localList r B U A n := by
  obtain ⟨X,Y,_,_,ls⟩ := Pins.listed r.ha r.p r.g r.hβ r.hβγ r.hγ r.hC ap r.hc cl.avail
  filter_upwards [ls] with n u P pref i hi
  obtain ⟨v,w,_⟩ := u P pref i hi
  exact ⟨_,_,v,w⟩

def slice (s₁ s₂ : ℝ) := Icc s₁ s₂ ∩ Ioi 0
def installment (B : ExtendedBackground) (p : LocalTestParams) (s₁ s₂ : ℝ) (f : LocalEdge P) :=
  2 * (n:ℝ)^(10*p.chi) * (f.dStar B.Tbar).real (slice s₁ s₂)

structure Hit (B : ExtendedBackground) (U : Pins.Calibration) (p : LocalTestParams) (A s₁ s₂ : ℝ)
    (e : LocalEdge P) (F : PulseProfile P e.left e.right) : Prop where
  peak : U.peak B e = some F
  fast : P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale
  high : (n:ℝ)^(1-4*p.chi) * e.initialScale^2 ≤ Section3.weight B A e
  big : (n:ℝ)^(3/10:ℝ) ≤ Section3.weight B A e
  low : ∀ f, e.Adj f → Section3.weight B A f ≤ (n:ℝ)^p.lamStar
  width : F.h ≤ (n:ℝ)^(-3*p.nu+3*p.chi)
  near : ∀ t ∈ Icc s₁ s₂, |t - F.tau| ≤ 2*(n:ℝ)^(-p.nu)
  paid : (n:ℝ)^(-10*p.chi) ≤ ∑ f ∈ e.neighbors, (f.dStar B.Tbar).real (slice s₁ s₂)

include tr in
lemma heavy_of_window (fast : P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale)
    (w : (n:ℝ)^(1-4*p.chi) * e.initialScale^2 ≤ Section3.weight B A e) :
    (n:ℝ)^(3/10:ℝ) ≤ Section3.weight B A e := by
  rw [tr.size] at fast
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) fast 2)
    (by positivity)).trans w)
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _),←Real.rpow_add (zero_lt_one.trans_le tr.old)]
  apply Real.rpow_le_rpow_of_exponent_le tr.old
  norm_num [LocalTestParams.chi]
  linarith [p.hnu_pos]

lemma exclusions (pref : r.Prefixes B A P) (u : i ≤ r.g + 1) :
    NoStrictPhysicalLocalTests P (r.q i) B.T B.Tbar A := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,v⟩ := pref i u
  exact v

include tr in
lemma neighbors_low (tests : NoStrictPhysicalLocalTests P p B.T B.Tbar A)
    (fast : P.N^(-(1/3:ℝ)+p.nu) ≤ e.initialScale)
    (w : (n:ℝ)^(1-4*p.chi) * e.initialScale^2 ≤ Section3.weight B A e) :
    ∀ f, e.Adj f → Section3.weight B A f ≤ (n:ℝ)^p.lamStar := by
  intro f m
  rw [←tr.bill,←tr.size]
  apply tests.deflection e f m
  rw [tr.size,show (e.omega B.T B.Tbar A).real univ = _ from tr.bill e]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_lt (by rw [←tr.size];linarith [tr.three]) ?_)
    (sq_pos_of_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos P.hN _) fast))) w
  unfold LocalTestParams.chi LocalTestParams.rhoStar
  linarith [p.hlamStar_lo,p.hlam_pos,p.hnu_lt]

include tr in
lemma arise (pref : r.Prefixes B A P) (listed : localList r B U A n) (u : i ≤ r.g + 1)
    (occurs : Stop.intervalHit B (r.q i) A e P.t₁) :
    ∃ s₁ s₂ F, Hit B U (r.q i) A s₁ s₂ e F := by
  obtain ⟨fast,x,y,_,_,_,size,hw,ds⟩ := occurs
  obtain ⟨_,_,v,eq⟩ := listed P pref i u
  have w := hw.trans (wt_le tr _ _)
  rw [Wend e _ _ _ tr.nn] at hw
  obtain ⟨_,F,h,wd,t,mt,mt'⟩ := v.interval_occurrence e x y fast hw
  rw [eq] at h
  rw [tr.size] at w wd size ds
  refine ⟨x,y,F,h,fast,w,heavy_of_window tr fast w,neighbors_low tr (exclusions pref u) fast w,
    wd,?_,?_⟩
  · change |t-F.tau| ≤ P.N^(-(r.q i).nu)/10 at mt'
    rw [tr.size] at mt'
    intro s ms
    rw [abs_le] at mt' ⊢
    constructor <;> linarith [ms.1,ms.2,mt.1,mt.2]
  · simp_rw [Dend _ _ tr.nn] at ds
    exact ds

end
end CoulombR3.Section3.WindowTest
