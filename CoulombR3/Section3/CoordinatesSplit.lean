import CoulombR3.Section3.CoordinatesForest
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

variable (est : Measured B U p₁ p A M v w b H T.size T.l.one T.r.one k S t)
    (np : Nonpair T B U p v H L t J) (lane : Lane P B U p A d M) (hm : 1 ≤ M)
    (fit : L.Fits (duration P Q))
include est np lane hm fit

theorem nonpair_bill (a1 : duration P Q ≤ 1) (hr : |r| ≤ 1) (dis : Disjoint S₀ J)
    (sub : J ⊆ U₀) (reg : (L.matrix T.ha (lastStage T S₀ U₀ r)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S₀ U₀ r) Y) (b0 : 0 ≤ ρ)
    (cb : L.Cost T.ha (lastStage T S₀ U₀ r) (T.feedback H.verts) 0 ρ Y)
    {N : ℝ} (hN : (J.card:ℝ) ≤ N) :
    L.Cost T.ha (lastStage T S₀ U₀ r) (T.pile J) (flat (C₀ U M))
      (N * (nearFee p (C₀ U M) ρ n + thin p n)) Y := by
  let p' := fun e => matched B U p (edge H T.size T.l.one e)
  let I := J.filter p'
  let O := J.filter fun e => ¬ p' e
  have a := Finset.filter_subset p' J
  have o := Finset.filter_subset (fun e => ¬ p' e) J
  have z := match_exclusive lane T.size T.l.one (a.trans np.mem)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have hm' := C₀_nn U hm
  have ds : 0 ≤ D₀ p n := by unfold D₀; positivity
  have w := matching_bill (M:=I) a1 hr (Disjoint.mono_right a dis) (a.trans sub) fit reg y cb
    hm' ds b0 z (p:=p) (β:=(n:ℝ)^(-p.nu))
    (fun i j h => nonpair_on est np i j (a h) (Finset.mem_filter.mp h).2)
  have v := nonpair_off est np fit reg (last_dynamic T S₀ U₀ r) y o
    (fun _ h => (Finset.mem_filter.mp h).2)
  have eq : I ∪ O = J := Finset.filter_union_filter_not_eq .. 
  have dd : Disjoint I O := Finset.disjoint_left.mpr
    (fun _ i e => (Finset.mem_filter.mp e).2 (Finset.mem_filter.mp i).2)
  rw [← eq,T.pile_union _ _ dd]
  refine (w.add v).mono (add_zero _).le ?_ y.1
  have ci : (I.card:ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card a)).trans hN
  have co : (O.card:ℝ) ≤ N := (Nat.cast_le.mpr (Finset.card_le_card o)).trans hN
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ci (mul_nonneg (by norm_num) (tariff_nn hm' ds b0 (by positivity))))
    (mul_le_mul_of_nonneg_right co (by unfold thin; positivity))

end
end CoulombR3.Section3.Coordinates
