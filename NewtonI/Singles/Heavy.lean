import NewtonI.Singles.Hit

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Singles
open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial Timing
noncomputable section
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
open CoulombR3.Section3.Coordinates NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open CoulombR3.Section3.Coordinates.Range
open CoulombR3.Section2.Sync Reduction Reduction.Blocks Replay TreeVolume NewtonI.Tree FirstEquality
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {t₀ : H.verts → ℝ}
  {v : TreeVolume.Times q} {o : Orientation q} {use : Set (Ed q)}
open Pair Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e f : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

lemma boosted_lower {N w u c : ℝ} (hn : 1 ≤ N) (hu : N^(-(7:ℝ)/25) < u)
    (hw : 0 < w) (pay : N*u^2 ≤ c*w) (cheap : c ≤ N^((1:ℝ)/10)) :
    N^((1:ℝ)/3) ≤ w := by
  have p : 0 < N := by linarith
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos p ((1:ℝ)/10))
  refine le_trans ?_ (pay.trans (mul_le_mul_of_nonneg_right cheap hw.le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_pos_of_pos p _).le hu.le 2) p.le)
  rw [←Real.rpow_mul_natCast p.le,←Real.rpow_add p]
  calc
    _ ≤ N^((1:ℝ) + (-(7:ℝ)/25)*↑(2:ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    _ = _ := by rw [Real.rpow_add p,Real.rpow_one]

lemma heavy_depth (m : Matches bg A A.n) (a : Tuned bg ch Mp C₀ A.n) (s : PrefixOK P ch C₀)
    {r : ℝ} (v : DepthBand P e r δ) :
    P.N ^ ((1:ℝ)/3) ≤ P.G.w e := by
  apply boosted_lower P.one v.above (P.G.ww e) (P.boosted_mass s.stop v.deep)
  have cheap := boost_half_of P a.base m s.choice
  have l : P.Z ≤ Real.log P.N := P.zLog e
  refine (mul_le_mul_of_nonneg_left l (boost_pos A).le).trans (cheap.trans ?_)
  exact Real.rpow_le_rpow_of_exponent_le P.one (by
    have y : P.q.c = cf bg err := by rw [s.choice];rfl
    linarith [eps_small bg h₀,cf_pos bg h₀])

variable {u : Levels A.n}

lemma Hit.mass (v : Hit P ch e u) (m : Matches bg A A.n)
    (a : Tuned bg ch Mp C₀ A.n) (s : PrefixOK P ch C₀) :
    P.N^zeta bg < P.G.w e := by
  cases u with
  | none =>
    have r := P.G.fuse_weight P.L (P.sizes s.stop) (P.binary_fuse v.1)
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (by rw [Tree.nu_eq s]; exact zeta_nu bg)) r
  | some j =>
    exact lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt P.G.N_one
      (by linarith [zeta_nu bg,nu_pos bg])) (heavy_depth m a s v)

lemma Hit.cases (v : Hit P ch e u) (m : Matches bg A A.n)
    (a : Tuned bg ch Mp C₀ A.n) (s : PrefixOK P ch C₀) :
    P.Cases (ranks bg err h₀) ch.c ch.B (alpha bg) (k1 bg err)
      (dimer e) (tilt P bg h₀ e) (tiltFloor P bg) :=
  pair_case ch ((Real.rpow_le_rpow_of_exponent_le P.one
    (by linarith [zeta_pos bg] : (-2:ℝ) ≤ zeta bg)).trans (v.mass m a s).le)

lemma replace_bound {r : ℝ} (v : DepthBand P e r δ) (m : Matches bg A A.n)
    (a : Tuned bg ch Mp C₀ A.n) (s : PrefixOK P ch C₀) :
    P.N ^ (1 / 3 : ℝ) / (P.G.path e).L ^ 2 ≤ P.G.w e :=
  (div_le_self (Real.rpow_pos_of_pos P.nn _).le (one_le_pow₀
    (one_lt_log_of_three_le (P.G.path e).sample).le)).trans (heavy_depth m a s v)

end
end NewtonI.Singles

