import CoulombR3.Section3.NearHeight
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.NearAngle
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord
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

def Raised (B : ExtendedBackground) (U : Pins.Calibration) (A : ℝ) (Y : Full n)
    (e : LocalEdge P) :=
  name e ∈ Y.edgeSet ∧ (n:ℝ)^mu₀ ≤ Section3.weight B A e ∧
    (n:ℝ)^(-(2*iota₀)) ≤ U.angle B e

lemma heavy (u : Height r B U A mu₁ n) (pref : r.Prefixes B A P) (p : 1 ≤ (n:ℝ))
    (z : Raised B U A Y e) : Funded B A e := by
  have pl := zero_lt_one.trans_le p
  apply le_trans _ (u P pref e)
  have g : (n:ℝ)^(1-mu₀) ≤ (n:ℝ)^(-mu₁)*((n:ℝ)*((n:ℝ)^(-(2*iota₀)))^2) := by
    rw [←Real.rpow_mul_natCast pl.le,
      show ∀ a : ℝ, (n:ℝ)*(n:ℝ)^a = (n:ℝ)^(1+a) by
        intro a;rw [Real.rpow_add pl,Real.rpow_one],←Real.rpow_add pl]
    exact Real.rpow_le_rpow_of_exponent_le p (by norm_num [mu₀,mu₁,iota₀])
  apply (mul_le_mul_of_nonneg_right g (sq_nonneg e.initialScale)).trans
  rw [mul_assoc,mul_right_comm (n:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z.2.2 2)
      (by positivity)) (by positivity)

def Marked (r : Coordinates.Range) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (Y : Full n)
    (e : LocalEdge P) :=
  name e ∈ Y.edgeSet ∧ name e ∈ Pins.actualF (labels hn hc) r.ν

lemma mark_of (z : ¬ Unmarked r hn hc Y) : ∃ e, Marked r hn hc Y e := by
  unfold Unmarked at z
  push Not at z
  obtain ⟨j,w,v⟩ := z
  have eq : name (labels hn hc j) = j := labels_spec hn hc j (Finset.mem_filter.mp v).2.1
  exact ⟨_,eq.symm ▸ w,by rw [eq];exact v⟩

def scaleMark (r : Coordinates.Range) := (1/3:ℝ)-5*r.p.nu

include num in
lemma slow_large : mu₀ < scaleMark r := by
  have h := nu num
  norm_num [scaleMark,mu₀,mu₁] at *
  linarith

include num run pr in
lemma slow_high (m : Marked r hn hc Y e) :
    (n:ℝ)^(scaleMark r) ≤ Section3.weight B A e ∧ Funded B A e := by
  obtain ⟨_,t⟩ := run.panel.lit.view.chart.restore Y .plain
  obtain ⟨w⟩ := t.window.lane P pr.pref 0 (Nat.zero_le _)
  rw [r.initial] at w
  have tm := (Finset.mem_filter.mp m.2).2.2
  rw [Pins.upper,r.start,show labels hn hc (name e) = e from labels_inverse hn hc e] at tm
  have z := (w.tests.fusion e tm).2.1
  have size := (physical pr.pref.first).size
  rw [size,omega_weight pr.pref.first (by rw [size];exact run.panel.size) run.panel.pos _] at z
  refine ⟨z,?_⟩
  have pn : 1 ≤ (n:ℝ) := by linarith [run.panel.size]
  rw [size] at tm
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ e.initialScale from (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans (locate_scale pn pr.pref e).1) tm 2)
      (by positivity)) (le_trans ?_ z)
  rw [←Real.rpow_mul_natCast (zero_le_one.trans pn),←Real.rpow_add (zero_lt_one.trans_le pn)]
  apply Real.rpow_le_rpow_of_exponent_le pn
  have h := nu num
  norm_num [mu₀,mu₁] at *
  linarith

end
end CoulombR3.Section3.NearAngle
