import CoulombR3.Section3.WindowReplace
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.WindowTest
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread Anchor OneChord NearAngle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1000000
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

variable {u₁ u₂ : Core a.q a.J}
    (el : label a.q u₁.val = name e) (fl' : label a.q u₂.val = name f)
    (root : a.ξ.val.val = e.left)
    (tab : Pins.Timetable P B U r.base A d bM)
    {req : Pins.Request n} (legal : a.Legal B U A k b hn hc req)
    (given : name e ∈ req.prescribed)
    (elig : t₀ ∈ a.useTimes B U A d bM Z k b hn hc req)
variable (panel : Panel r B U bM ε d Z D₀ A C k b n data)
    (l₀ : p₁.Lives B U bM d Z A k b hn hc t₀)
    (rel : p₁.RelationAt P (project a.q t₀) z₂)
    (level : e.initialScale ≤ Q)

include vc panel l₀ el in
lemma velocity_bound (fit : U.fits e F₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖history P t e.right-history P t e.left‖ ≤ Mount.width r B U * e.initialScale := by
  have h₁ := (F₁.hq t ht).2
  rw [fit.2.2.2.1,fit.1] at h₁
  unfold Mount.width
  rw [mul_assoc]
  have r₁ := size_one r B
  refine le_trans (b:=2*sizeR r B * P.qScale e.left e.right t) ?_
    (mul_le_mul_of_nonneg_left h₁ (by linarith))
  have h₂ : ‖recorded P e.left e.right t‖ ≤ sizeR r B := by
    have h₃ := (l₀.realizes vc).bounded (s:=t) panel.lit
    have h₄ := h₃ (a.turn.child u₁.val) ht
    have h₅ := h₃ (a.turn.father u₁.val) ht
    rcases endpoints el with h|h
    · rw [h.1] at h₄;rw [h.2] at h₅; exact max_le h₄ h₅
    rw [h.1] at h₄;rw [h.2] at h₅; exact max_le h₅ h₄
  rw [norm_sub_rev,GroupSystem.qScale]
  rcases min_choice (1:ℝ) (P.r e.left e.right t + ‖P.vRel e.left e.right t‖ +
    (Real.sqrt (P.N * P.r e.left e.right t))⁻¹) with b|b
  · rw [b,mul_one,two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((norm_fst_le _).trans h₂) ((norm_snd_le _).trans h₂))
  rw [b]
  have q := F₁.hsep t ht
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith))
  exact max_le (show P.r e.left e.right t ≤ _ from
    by linarith [norm_nonneg (P.vRel e.left e.right t),
      inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r e.left e.right t))])
    (show ‖P.vRel e.left e.right t‖ ≤ _ from
      by linarith [inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r e.left e.right t))])


include rk in
lemma forest (u : Core a.q a.J) : u.val.val ∈ a.q.order.forest.edgeSet := by
  have zero := a.rank_one (by rw [rank_map _ a.conn,rk];decide)
  by_contra bad
  have p : 0 < insideCost a.q a.J := Finset.card_pos.mpr
    ⟨u.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad,u.property⟩⟩
  omega

include vc panel l₀ rel el hit level in
lemma true_velocity (fr : u₁.val.val ∈ a.q.order.forest.edgeSet)
    (per : u₁.val.val ∈ a.q.order.R.edgeSet → u₁.val ∈ p₁.use) :
    ‖(z₂.1 u₁.val).2‖ ≤ Mount.width r B U * Q := by
  have m := l₀.realizes vc
  have ok := m.clock u₁.val
  let t := project a.q t₀ u₁.val
  have tm : pin t ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ok.2 m.physical_copy.nn⟩
  have bound := (velocity_bound vc el panel l₀ (U.peak_fits hit.peak) tm).trans
    (mul_le_mul_of_nonneg_left level (Mount.width_pos ..).le)
  rw [rel.kept u₁.val fr,datum,ite_eq_right (fun b => b.2 (per b.1)),TreeVolume.truth,Restoration.segment]
  rcases endpoints el with h|h <;> rw [h.1,h.2]
  · rw [norm_sub_rev] at bound
    exact le_trans (norm_snd_le (history P (pin t) e.left-history P (pin t) e.right)) bound
  exact le_trans (norm_snd_le (history P (pin t) e.right-history P (pin t) e.left)) bound

end
end CoulombR3.Section3.WindowTest
