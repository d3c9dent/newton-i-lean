import CoulombR3.Section3.CoordinatesMissing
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


open Sync Reduction.Blocks PinMoment
variable {P Q : GroupSystem n} {V : Set (Fin n)}
variable {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration} {p₁ p : LocalTestParams}
  {A M v w b Y X : ℝ} {H : Full n} {k : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {D : Path (duration P Q) (Op (State n))} {e : Sym2 H.verts}

variable {F : Finset (Sym2 (Fin n))} {Z ζ α ε c d ρ r : ℝ} {g R K : ℕ}
  {J S₀ U₀ : Finset (Sym2 H.verts)}

variable {O : Finset (Sym2 H.verts)}

structure Nonpair (T : Twin P Q) (B : ExtendedBackground) (U : Pins.Calibration)
    (p : LocalTestParams) (v : ℝ) (H : Full n) (L : Layout H.verts)
    (t : Pins.Times n) (J : Finset (Sym2 H.verts)) : Prop where
  mem : J ⊆ edges H.coe
  seen : ∀ e ∈ J, -1 ≤ t (embedEdge H e)
  row : ∀ e ∈ J, Twin.Listed L t e
  large : ∀ e ∈ J, P.N^(-(1/3:ℝ)+v) < (edge H T.size T.l.one e).initialScale
  large' : ∀ e ∈ J, Q.N^(-(1/3:ℝ)+v) < (edge H T.size T.r.one e).initialScale
  same : ∀ e ∈ J, matched B U p (edge H T.size T.l.one e) ↔ matched B U p (edge H T.size T.r.one e)

def C₀ (U : Pins.Calibration) (M : ℝ) := 4*PinMoment.constant U M
def D₀ (p : LocalTestParams) (N : ℝ) := 4*N^(-10*p.chi)
def thin (p : LocalTestParams) (N : ℝ) := 4*N^(-p.chi/2)
def nearFee (p : LocalTestParams) (C ρ N : ℝ) :=
  2*tariff C (D₀ p N) ρ (N^(-p.nu))

lemma C₀_nn (U : Pins.Calibration) (hm : 1 ≤ M) : 0 ≤ C₀ U M := by
  unfold C₀ PinMoment.constant
  positivity [U.hc,U.ht,show 0 < M by linarith]

lemma tariff_nn {C δ β : ℝ} (c : 0 ≤ C) (d : 0 ≤ δ) (b : 0 ≤ ρ) (h : 0 ≤ β) :
    0 ≤ tariff C δ ρ β := add_nonneg (mul_nonneg (rem_nn c d b) c) (by positivity)

variable (est : Measured B U p₁ p A M v w b H T.size T.l.one T.r.one k S t)
    (np : Nonpair T B U p v H L t J)
include est np

theorem nonpair_off (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    (dyn : Dynamic D) (y : L.Bound T.ha D Y)
    (sub : O ⊆ J) (h : ∀ e ∈ O, ¬ matched B U p (edge H T.size T.l.one e)) :
    L.Cost T.ha D (T.pile O) 0 (O.card * thin p n) Y := by
  have q (e) (a : e ∈ O) : L.Cost T.ha D (T.term e) 0 (thin p n) Y :=
    Twin.off_bill est (embedded (np.mem (sub a))) y fit reg dyn (np.seen _ (sub a)) (np.row _ (sub a))
      (np.large _ (sub a)) (np.large' _ (sub a)) (h e a)
      ((np.same e (sub a)).not.mp (h e a))
  simpa only [Twin.pile,Finset.sum_const_zero,Finset.sum_const,nsmul_eq_mul,mul_zero] using
    Layout.Cost.sum O T.term (fun _ => 0) (fun _ => thin p n) q

theorem nonpair_on (i j : H.verts) (h : s(i,j) ∈ J)
    (m : matched B U p (edge H T.size T.l.one s(i,j))) :
    ∃ s, L.Link i j s ∧ Near T p i j s (C₀ U M) (D₀ p n) ((n:ℝ)^(-p.nu)) := by
  have mem := embedded (np.mem h)
  obtain ⟨a,b,g⟩ := (est.forest _ mem (np.seen _ h) (np.large _ h) (np.large' _ h) (np.same _ h)).2 m
  refine ⟨_,np.row _ h i j rfl,fun e => Twin.distinct mem (congrArg Subtype.val e),a,b,?_⟩
  exact (neighbors_integral T (embedEdge H s(i,j))
    (W:=window p n (duration P Q) (pin (t (embedEdge H s(i,j))))) inter_subset_left).trans_le g

end
end CoulombR3.Section3.Coordinates
