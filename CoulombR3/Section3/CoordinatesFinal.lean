import CoulombR3.Section3.CoordinatesEndFee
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


open PinMoment
variable {N X Y P η δ K J x y e d A C σ α ε w b : ℝ}

variable {p : LocalTestParams}

theorem final_room (c : 0 ≤ C) (h : p.chi/5 ≤ min α σ) (e : 2*ε ≤ α/2)
    (a0 : 0 ≤ A) (d0 : 0 ≤ d) (dd : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, Room (N^(p.chi/1000)) (N^(p.chi/500)) (flat C)
      (lateFee p C α σ A ε d N) δ := by
  have pc : 0 < p.chi := by unfold LocalTestParams.chi; positivity [p.hnu_pos]
  have pp : 0 ≤ flat C := by unfold flat; positivity [gain_nn c]
  filter_upwards [late_bound c h e a0 d0,
    room dd (show 0 ≤ 1+flat C by positivity) (show (0:ℝ) ≤ 1 by norm_num)
      (show p.chi/1000 + 0 < p.chi/500 by linarith)
      (show p.chi/1000 + 0 + (-p.chi/20) < 0 by linarith)] with N z f
  exact f _ _ pp z.1 (by simp) (by simpa using z.2)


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

variable {R' : Exterior.Rules (Fin n)} {σ δ D₀ : ℝ}

theorem install_final (fb : Control R' T (feed α σ n)) (rh : R'.H = H)
    (l : Sparse H A ε α T.size T.l.one) (q : Sparse H A ε α T.size T.r.one)
    (dis : Disjoint S₀ J) (eq : S₀ ∪ J = edges H.coe) (hN : (J.card:ℝ) ≤ D₀*Real.log n)
    (ro : Room ((n:ℝ)^(p.chi/1000)) ((n:ℝ)^(p.chi/500)) (flat (C₀ U M))
      (lateFee p (C₀ U M) α σ A ε D₀ n) δ)
    (old : L.Bound T.ha (T.base S₀) ((n:ℝ)^(p.chi/1000)))
    (reg : (L.matrix T.ha (T.base S₀)).det ≠ 0) :
    (L.matrix T.ha T.whole).det ≠ 0 ∧ L.Bound T.ha T.whole ((n:ℝ)^(p.chi/500)) ∧
    Real.exp (-δ)*|(L.matrix T.ha (T.base S₀)).det| ≤ |(L.matrix T.ha T.whole).det| := by
  have e := last_eq T dis eq
  rw [lastStage,stage,one_smul] at e
  rw [← e]
  exact ro.use fit old reg (last_acc T (J ∪ holes H)) (fun r hr ok Y y =>
    final_bill est np lane hm fit fb rh l q dis hN (by rw [abs_of_nonneg hr.1]; exact hr.2) ok y)

end
end CoulombR3.Section3.Coordinates
