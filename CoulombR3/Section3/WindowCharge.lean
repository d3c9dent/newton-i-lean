import CoulombR3.Section3.WindowHit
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

lemma neighbors_size (e : LocalEdge P) : e.neighbors.card ≤ 4*n := by
  let F (x : Fin n) := Finset.univ.image (fun j : Fin n => (x,j))
  let G (x : Fin n) := Finset.univ.image (fun j : Fin n => (j,x))
  have h : e.neighbors.image (fun f : LocalEdge P => f.val) ⊆ F e.left ∪ G e.left ∪ (F e.right ∪ G e.right) := by
    intro i y
    obtain ⟨f,m,rfl⟩ := Finset.mem_image.mp y
    simp only [Finset.mem_union,F,G,Finset.mem_image,Finset.mem_univ,true_and]
    have a : e.Adj f := by simpa [LocalEdge.neighbors] using m
    rcases a.2 with a|a|a|a
    · exact .inl (.inl ⟨f.right,by rw [a]; rfl⟩)
    · exact .inl (.inr ⟨f.left,by rw [a]; rfl⟩)
    · exact .inr (.inl ⟨f.right,by rw [a]; rfl⟩)
    · exact .inr (.inr ⟨f.left,by rw [a]; rfl⟩)
  have c (x : Fin n) : (F x ∪ G x).card ≤ n+n :=
    (Finset.card_union_le ..).trans (Nat.add_le_add
      (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
  rw [← Finset.card_image_of_injective e.neighbors (show Injective (fun f : LocalEdge P => f.val) from Subtype.val_injective)]
  exact (Finset.card_le_card h).trans ((Finset.card_union_le ..).trans
    ((Nat.add_le_add (c _) (c _)).trans (by omega)))

include tr in
lemma D_bound (f : LocalEdge P) (E : Set ℝ) :
    (f.dStar B.Tbar).real E ≤ A*Real.log (n:ℝ)*(f.omega B.T B.Tbar A).real E := by
  let := (Sync.omega_law f tr.zero B.hT B.hTbar tr.pos tr.three).finite
  have h := star_le tr.toPhysical B tr.pos tr.three f E
  rw [smul_apply,smul_eq_mul,tr.size] at h
  have d := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg tr.pos.le
    (Real.log_nonneg tr.old))] at d
  exact d

include tr in
lemma D_total (f : LocalEdge P) (E : Set ℝ) :
    (f.dStar B.Tbar).real E ≤ A*Real.log (n:ℝ)*Section3.weight B A f := by
  refine (D_bound tr f E).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg tr.pos.le (Real.log_nonneg tr.old)))
  simpa only [Wend f _ _ _ tr.nn] using wt_le tr f E

def usable (B : ExtendedBackground) (A : ℝ) (e : LocalEdge P) :=
  e.neighbors.filter fun f => (n:ℝ)^(-(6/5):ℝ) ≤ Section3.weight B A f

def discard (p : LocalTestParams) (A : ℝ) (n : ℕ) :=
  (4*n:ℝ) * (A*Real.log (n:ℝ)*(n:ℝ)^(-(6/5):ℝ)) ≤ (n:ℝ)^(-10*p.chi)/2

lemma discards (p : LocalTestParams) (ap : 0 < A) : ∀ᶠ n : ℕ in atTop, discard p A n := by
  have c : 1+p.a/2+ -(6/5) < -10*p.chi := by
    have h := p.hlam_lt
    norm_num at h
    rw [p.a_eq]
    unfold LocalTestParams.chi
    linarith [p.hnu_lt]
  filter_upwards [logs p ap,Anchor.pay c 8,eventually_ge_atTop 1] with n z y np
  have pl : 0 < (n:ℝ) := by exact_mod_cast np
  rw [Real.rpow_add pl,Real.rpow_add pl,Real.rpow_one] at y
  unfold discard
  linarith [mul_le_mul_of_nonneg_left z
    (show 0 ≤ (n:ℝ)*(n:ℝ)^(-(6/5):ℝ) by positivity)]

include tr hit in
lemma charged (ok' : discard p A n) :
    1 ≤ ∑ f ∈ usable B A e, installment B p s₁ s₂ f := by
  let T := fun f : LocalEdge P => (f.dStar B.Tbar).real (slice s₁ s₂)
  let b' := A*Real.log (n:ℝ)*(n:ℝ)^(-(6/5):ℝ)
  have bp : 0 ≤ b' := mul_nonneg (mul_nonneg tr.pos.le (Real.log_nonneg tr.old)) (by positivity)
  have z : ∑ f ∈ e.neighbors, T f ≤ ∑ f ∈ usable B A e, T f + (n:ℝ)^(-10*p.chi)/2 := by
    rw [usable,Finset.sum_filter]
    refine le_trans (b:=∑ f ∈ e.neighbors,
      ((if (n:ℝ)^(-(6/5):ℝ) ≤ Section3.weight B A f then T f else 0) + b')) ?_ ?_
    · refine Finset.sum_le_sum fun f _ => ?_
      split_ifs with h
      · exact le_add_of_nonneg_right bp
      rw [zero_add]
      exact (D_total tr _ _).trans (mul_le_mul_of_nonneg_left (le_of_not_ge h)
        (mul_nonneg tr.pos.le (Real.log_nonneg tr.old)))
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (show (e.neighbors.card:ℝ) ≤ 4*n by
      exact_mod_cast neighbors_size e) bp).trans ok')
  have lb : (n:ℝ)^(-10*p.chi)/2 ≤ ∑ f ∈ usable B A e, T f := by
    linarith [hit.paid.trans z]
  unfold installment
  rw [←Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lb (show 0 ≤ 2*(n:ℝ)^(10*p.chi) by positivity))
  rw [show -10*p.chi = -(10*p.chi) by ring,Real.rpow_neg (Nat.cast_nonneg _)]
  have pl := zero_lt_one.trans_le tr.old
  field_simp
  exact le_rfl

end
end CoulombR3.Section3.WindowTest
