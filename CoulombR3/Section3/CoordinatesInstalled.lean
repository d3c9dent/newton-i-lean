import CoulombR3.Section3.CoordinatesInner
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


open SimpleGraph Sync Reduction.Blocks PinMoment Replay
variable {P Q : GroupSystem n} {T : Twin P Q} {B : ExtendedBackground} {U : Pins.Calibration}
  {p p₁ : LocalTestParams} {A M v w b Y X δ σ : ℝ} {H : Full n}
  {D : Path (duration P Q) (Op (State n))} {k i j : ℕ} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
  {L : Layout H.verts} {F R : SimpleGraph H.verts} {d : H.verts → ℕ}
  {e : Sym2 H.verts} {E J Z : Finset (Sym2 H.verts)} {l : List (Move H.verts)}
  {a₀ b₀ : ℕ → ℝ}

variable {g h : ℝ} {z : ℕ} {W : CoordPowers z}


variable {π : Plan H.verts} {d₁ c ε α C B₁ : ℝ} {r : Exterior.Rules (Fin n)}

theorem det_bound
    (u : Ladder T L R (π.tree H.coe) B U p₁ p A M v k S t W a₀ b₀ g (toll z))
    (om : Omitted H R π g z)
    (conv : Convention L (π.tree H.coe) π S)
    (lft : Ledger L R π (rates B A a₀ b₀ H (π.tree H.coe) T.size T.l.one k))
    (rgt : Ledger L R π (rates B A a₀ b₀ H (π.tree H.coe) T.size T.r.one k))
    (pc : Chosen B p H π T.size T.l.one) (qc : Chosen B p H π T.size T.r.one)
    (hz : 0 < z) (sub : R ≤ π.tree H.coe) (sz : (edges R).card ≤ W.G)
    (grid : Grid T H L R d t C B₁ W.ε W.ν')
    (np : Nonpair T B U p v H L t (edges (π.tree H.coe) \ edges R))
    (lane : Lane P B U p A d₁ M) (hm : 1 ≤ M)
    (fb : Control r T (feed α σ n)) (rh : r.H = H)
    (l : Sparse H A ε α T.size T.l.one) (q : Sparse H A ε α T.size T.r.one)
    (cnt : ((edges H.coe).card:ℝ) ≤ c*Real.log n)
    (ro : Room ((n:ℝ)^(p.chi/1000)) ((n:ℝ)^(p.chi/500)) (flat (C₀ U M))
      (lateFee p (C₀ U M) α σ A ε c n) (toll z)) :
    L.Bound T.ha T.whole ((n:ℝ)^(p.chi/500)) ∧ 1/2 ≤ |(L.matrix T.ha T.whole).det| := by
  have init := grid.Gzero sz W.hε_pos.le W.hν_pos.le
  have mid := respbefore u om conv lft rgt pc qc init hz (toll_pos z)
  obtain ⟨ds,eq⟩ := Plan.partition om sub
  obtain ⟨_,f,d⟩ := install_final (u.estimates 0 hz) np lane hm u.fit fb rh l q ds eq
    ((Nat.cast_le.mpr (Finset.card_le_card np.mem)).trans cnt) ro mid.1 mid.reg
  refine ⟨f,le_trans ?_ ((mul_le_mul_of_nonneg_left mid.2 (Real.exp_pos _).le).trans d)⟩
  rw [← Real.exp_add,← neg_add]
  exact half (J:=z) (by linarith)

end
end CoulombR3.Section3.Coordinates
