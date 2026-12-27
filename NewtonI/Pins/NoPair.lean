import NewtonI.Pins.Chord

/-! A synchronized loop at a valid stage cannot contain a paired edge.
Use the smaller threshold in the cube, even though isolation comes from
the original, larger threshold. -/
open SimpleGraph MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Physical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open Trial Pair Weights Particles Prefix Passage CoulombR3.Section2 Timing
open CoulombR3.Section3 CoulombR3.Section3.Pins
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync NewtonI.Forest
namespace SyncPin
variable {A : Cover.Family} {R S : Trial A} {H : (Complete A.n).Subgraph}
  {C : Finset (Sym2 H.verts)} {e f : Sym2 H.verts} {bg : Background}
  {i j : ℕ} {a t : ℝ}

lemma stage_tiny (bg : Background) (hi : i ≤ (Gcut bg)) (hj : j < Powers.count (Gcut bg)) :
    pinA bg i j ≤ (1:ℝ) / 10 := by
  obtain ⟨_,h1,h2⟩ := pin_stage bg hi hj
  have x := (pinParam bg i).chi_le_ten_neg4
  norm_num at x
  linarith only [h1,h2,x]

lemma pair_scale_lower {l : Edge A.n} (b : R.PinFacts bg i) (s : R.Stopped)
    (h : R.G.Q l ≤ R.N ^ (-(1/3:ℝ)+pinLevels bg (i+1))) :
    R.G.isolated R.L l ∧ R.N ^ (-3*pinLevels bg (i+1)) / R.K ≤ R.G.h l := by
  have low : pinLevels bg i / 1000 ≤ R.L.nu / 1000 := b.chi
  have hv : pinLevels bg (i+1) ≤ R.L.nu := by
    linarith only [low, pinLevels_strictAnti bg (Nat.lt_succ_self i)]
  have fuse : R.G.fuse R.L l := h.trans (Real.rpow_le_rpow_of_exponent_le R.one
    (add_le_add le_rfl hv))
  have iso := R.G.fuse_iso R.L (R.sizes s) s.tests fuse
  have depth := ((R.sizes s).profiles l iso).depth
  have cube : R.N * R.G.Q l ^ 3 ≤ R.N ^ (3 * pinLevels bg (i+1)) :=
    R.G.fuse_cube (pinParam bg (i+1)) h
  refine ⟨iso,?_⟩
  rw [R.G.width,neg_mul,Real.rpow_neg R.nn.le,div_eq_mul_inv,← mul_inv]
  exact inv_anti₀ (mul_pos (mul_pos R.nn (pow_pos (R.G.QQ l) _)) (R.G.θ_pos l))
    (mul_le_mul cube depth (R.G.θ_pos l).le (Real.rpow_nonneg R.nn.le _))

lemma no_pair_numeric {N a v d K : ℝ} (hn : 1 < N) (hk : 0 < K) (u : K ≤ N^d)
    (hv : 0 < v) (ha : 100000*v < a) (hd : d < v / 100000) :
    K * N ^ (-a) < N ^ (-3*v) / K := by
  have hn0 : 0 < N := by linarith
  rw [lt_div_iff₀ hk]
  have pos := Real.rpow_pos_of_pos hn0 (-a)
  have pos' := Real.rpow_pos_of_pos hn0 d
  refine (mul_le_mul (mul_le_mul_of_nonneg_right u pos.le) u hk.le
    (mul_pos pos' pos).le).trans_lt ?_
  rw [← Real.rpow_add hn0,← Real.rpow_add hn0]
  exact Real.rpow_lt_rpow_of_exponent_lt hn (by linarith only [ha,hd,hv])

namespace Chord
variable (p : Chord R H C e (pinA bg i j)) (b : R.PinFacts bg i)
  (s : R.Stopped) (hj : j < Powers.count (Gcut bg))
include p b s hj

lemma no_pair (m : f ∈ C) :
    R.N ^ (-(1/3:ℝ)+pinLevels bg (i+1)) < R.G.Q (edgeOf R H f) := by
  by_contra! h
  obtain ⟨iso,lo⟩ := pair_scale_lower b s h
  have hp : 0 < R.K := by linarith only [R.sync_large]
  have step := p.width_bound m s (stage_tiny bg b.index hj) iso
  have num := no_pair_numeric R.G.N_one hp b.Ksmall (pinLevels_pos bg (i+1))
    (pin_stage bg b.index hj).1 (pin_d2_small bg (Nat.succ_le_succ b.index))
  exact num.not_ge (lo.trans (step.trans (mul_le_mul_of_nonneg_left p.delay_le hp.le)))

lemma speed_floor (g : Gap H R.pinQ R.N (pinLevels bg) i) (m : f ∈ C) :
    R.N ^ (-(1/3:ℝ)+pinLevels bg i) ≤ R.G.Q (edgeOf R H f) :=
  (g _ (p.inside m)).resolve_left (p.no_pair b s hj m).not_ge

end Chord
end SyncPin
end
end NewtonI.Physical
