import CoulombR3.Section3.RestoreArc
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Restoration
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : ExtendedBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n} {r : Pins.Request n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size

variable {J : Set ℝ} {s t₀ z : ℝ} {g : ℝ → ℝ}

lemma apart (b : duration P Q ≤ 1) (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    |t₀-s| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.2,ht.1,b],by linarith only [ht.2,hs.1,b]⟩

lemma restrict (h : J ⊆ common P Q) (c : ContinuousOn g (common P Q))
    (p : ∀ u ∈ common P Q, 0 ≤ g u) :
    (∫ u in J, g u) ≤ ∫ u in common P Q, g u :=
  setIntegral_mono_set (c.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc p) (Eventually.of_forall h)

lemma inflate (T : Twin P Q) (e : Sym2 (Fin n)) (L : ℝ) (hl : 0 ≤ L)
    (b : duration P Q ≤ 1) (h : J ⊆ common P Q)
    (c : ContinuousOn g (common P Q)) (p : ∀ u ∈ common P Q, g u ∈ Icc (0:ℝ) 1)
    (m : (∫ u in common P Q, g u * T.K e u) ≤ M) :
    (∫ u in J, g u * (2*T.K e u+L)) ≤ 2*M+L := by
  have kc := K_cont T e
  have nn (u) (hu : u ∈ common P Q) : 0 ≤ g u * (2*T.K e u+L) :=
    mul_nonneg (p u hu).1 (add_nonneg (mul_nonneg (by norm_num) (K_nonneg T e hu)) hl)
  refine le_trans (restrict h (c.mul ((continuousOn_const.mul kc).add continuousOn_const)) nn) ?_
  have k : IntegrableOn (fun u => 2*(g u*T.K e u)) (common P Q) := ((c.mul kc).integrableOn_compact (μ:=volume) isCompact_Icc).const_mul (2:ℝ)
  have j : IntegrableOn (fun _ => L) (common P Q) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have b₀ : (∫ u in common P Q, L) ≤ L := by
    rw [show common P Q = Icc 0 (duration P Q) from rfl,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le T.ha, intervalIntegral.integral_const,
      smul_eq_mul,sub_zero]
    exact mul_le_of_le_one_left hl b
  have q : (∫ u in common P Q, 2*(g u*T.K e u)+L) ≤ 2*M+L := by
    rw [integral_add k j,integral_const_mul]
    exact add_le_add (by linarith) b₀
  refine le_trans (setIntegral_mono_on ((c.mul
    ((continuousOn_const.mul kc).add continuousOn_const)).integrableOn_compact isCompact_Icc)
    (k.add j) measurableSet_Icc ?_) q
  intro u hu
  dsimp
  linarith only [mul_le_of_le_one_left hl (p u hu).2]

variable {e : Sym2 (Fin n)}
lemma widened (h : Control T e v C) (L : ℝ) (hl : 0 ≤ L) (b : duration P Q ≤ 1)
    (j : J ⊆ common P Q) :
    (∫ u in J, 2*T.K e u+L) ≤ 2*(C*amp v n)+L ∧
    ∃ z, (∫ u in J, |u-z| * (2*T.K e u+L)) ≤ 2*C+L := by
  constructor
  · simpa only [one_mul] using inflate T e L hl b j (g:=fun _ => 1) continuousOn_const
      (fun _ _ => ⟨zero_le_one,le_rfl⟩) (M:=C*amp v n) (by simpa using h.mass)
  obtain ⟨z,mem,m⟩ := h.moment
  exact ⟨z,inflate T e L hl b j (g:=fun u => |u-z|)
    (continuousOn_id.sub continuousOn_const).abs (fun u h => ⟨abs_nonneg _,apart b mem h⟩) m⟩

end
end CoulombR3.Section3.Restoration
