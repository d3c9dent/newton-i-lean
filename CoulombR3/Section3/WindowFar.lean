import CoulombR3.Section3.WindowSeparation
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

variable (tab : Pins.Timetable P B U r.base A d bM)
  (est : Tails p U A n) (ht : Height r B U A mu₁ n) (pref : r.Prefixes B A P)
  (dd : d ≤ p.nu) (w₁ : Section3.weight B A f ≤ (n:ℝ)^p.lamStar)
  (large : P.N^(-p.a/2) < (f.dStar B.Tbar).real univ)
  (acc : s ∉ Pins.exceptions B U r.base A d f)

include tr tab est ht pref dd w₁ large acc in
lemma separated (a' : r.base.a = p.a) (sep : ∀ t ∈ Icc s₁ s₂, band n p ≤ |t-s|) :
    (f.dStar B.Tbar).real (slice s₁ s₂) ≤ band n p*Section3.weight B A f := by
  have pn : 1 < (n:ℝ) := by rw [←tr.size];linarith [tr.three]
  have pl := zero_lt_one.trans pn
  have bp := band_pos pl p
  have h := largeD tr est.logs large
  have ok := Pins.accepted B U r.base A d f acc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h bp.le)
  by_cases is : f.IsolatedAtSpeed B.toVlasovBackground U.ε
  · have okc : Pins.centred B U A f := by
      refine ⟨is,?_⟩
      rw [tr.bill,tr.size]
      refine le_trans (Real.rpow_le_rpow_of_exponent_le pn.le ?_) h
      have c := p.hlam_lt
      norm_num at c
      rw [p.a_eq];linarith
    obtain ⟨F,pk⟩ := (tab.peak f).mpr is
    have atF : |s-F.tau| ≤ P.N^d*F.h := by
      simpa only [Pins.centralBand,mem_ofPred_eq,Pins.Calibration.width,Pins.Calibration.centre,
        pk,Option.elim_some] using ok.2.2.1 okc
    have u := peak_first f F (Real.rpow_nonneg P.hN.le _) atF
    rw [←peak_angle pk,(U.peak_fits pk).2.1,tr.size] at u
    refine le_of_mul_le_mul_left ((tail_moment tr f sep).trans (u.trans
      (le_trans ?_ est.near))) bp
    have up := angle_small pref p pn ht w₁
    have q : 0 ≤ U.angle B f := by
      rw [peak_angle pk]
      unfold pulseTheta
      positivity [P.hN,F.p_pos,F.hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le pn.le dd)) (by positivity [U.hc]))
        up q (by positivity [U.hc])
  have rec₀ : Pins.recent B U r.base f := ⟨is,by rw [a']; exact large⟩
  exact (recent_tail tr tab rec₀ (ok.2.2.2 rec₀) est.tiny sep).trans est.far

include tr tab est ht pref dd large acc hit in
lemma keep_time (a' : r.base.a = p.a) (adj : e.Adj f) (hm : 1 ≤ bM)
    (bd : bM*(n:ℝ)^(-3*p.nu+3*p.chi) ≤ band n p)
    (near : |t-F₁.tau| ≤ bM*F₁.h) :
    (f.dStar B.Tbar).real (slice s₁ s₂) ≤
      ((if |s-t| ≤ 5*band n p then A*Real.log (n:ℝ) else 0) + band n p)*Section3.weight B A f := by
  split_ifs with g
  · refine (D_total tr f _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (band_pos (zero_lt_one.trans_le tr.old) p).le) ?_)
    rw [←tr.bill];exact measureReal_nonneg
  rw [zero_add]
  apply separated tr tab est ht pref dd (hit.low _ adj) large acc a'
  intro y m
  have h := close hit near hm bd m
  rw [abs_sub_comm y s]
  have nn := band_pos (zero_lt_one.trans_le tr.old) p
  linarith [abs_sub_le s y t]

end
end CoulombR3.Section3.WindowTest
