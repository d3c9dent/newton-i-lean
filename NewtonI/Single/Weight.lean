import NewtonI.Single.Hard

open Filter Set Function MeasureTheory Metric SimpleGraph
open scoped ENNReal NNReal Interval Topology Sym2 Classical
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
namespace NewtonI.Coarse.Single
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 550
set_option synthInstance.maxHeartbeats 95000
open TreeVolume CoulombR3.Section3.Coordinates CoulombR3.Section3.Coordinates.Range
open Reduction.Blocks Replay
attribute [local instance high] Replay.liveEq
open NewtonI.Single

open NewtonI.Particles Physical Physical.Trial
open NewtonI.Coordinates NewtonI.Tree Physical.PinLedger Physical.SyncPin Timing
open NewtonI.Tree.PriceData
variable {A : Cover.Family} {P Q : Trial A}
  {bg : Physical.Background} {err C₀ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H} {q : Branch H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
  {x y z : H.verts} {d a s C G K : ℝ} {L : Layout H.verts}
  {v : Times q} {o : Orientation q} {use : Set (Ed q)}
  {w : FixedLabels p} {tag : Set (Ed q)} {B : Kit}
  {j : Ed q} {e : Edge A.n} {i i₀ i₁ : Fin A.n} {t : ℝ}
  {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
  {g : H.verts → RoughPin} {D : RoughSpatialField} {z₃ : PhasePoint}
  {a₁ b₁ y₁ y₂ : H.verts}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.fine Pins.Powers.levels Sync.size

open Reduction
lemma forbid_hard {I : Type} (J : Finset I) (f : I → ℝ) {N δ : ℝ}
    (hn : 1 < N) (hd : δ < 1/100) (sz : J.card ≤ 302)
    (lo : ∀ e ∈ J, N^(-alpha0) ≤ f e) (hi : ∏ e ∈ J, f e ≤ N^(1+δ))
    {e b : I} (a : e ∈ J) (c : b ∈ J) (u : N^(8/25:ℝ) ≤ f e) (l : N^(7/10:ℝ) < f b) :
    e = b := by
  by_contra ne
  have np := zero_lt_one.trans hn
  have d : b ∈ J.erase e := Finset.mem_erase.mpr ⟨Ne.symm ne,c⟩
  let S := (J.erase e).erase b
  have sub : S ⊆ J := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have k : (S.card:ℝ) ≤ 302 := by exact_mod_cast (Finset.card_le_card sub).trans sz
  have small : 1+δ < 8/25+(7/10+ -alpha0*(S.card:ℝ)) := by
    norm_num [alpha0,beta0,gamma0]; linarith
  have v := Real.rpow_lt_rpow_of_exponent_lt hn small
  rw [Real.rpow_add np (8/25:ℝ),Real.rpow_add np (7/10:ℝ),Real.rpow_mul_natCast np.le] at v
  have bnd : (N^(-alpha0))^S.card ≤ ∏ i ∈ S, f i := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i m => lo i (sub m))
  rw [← Finset.mul_prod_erase J _ a,← Finset.mul_prod_erase _ _ d] at hi
  exact v.not_ge ((mul_le_mul u (mul_le_mul l.le bnd (by positivity)
    (le_trans (by positivity) l.le)) (by positivity) (le_trans (by positivity) u)).trans hi)



def Specified (P : Trial A) (e : Edge A.n) :=
  P.P.tiny e ∨ (P.deep e ∧ P.N ^ (-(7:ℝ)/25) < P.G.Q e)

lemma from_special {opt : Special} {s : P.Stopped} {d : ℝ} {t : Signal}
    (m : opt.At P s q j d t) : Specified P (physicalEdge P q j) := by
  cases opt with
  | binary => exact .inl m.1
  | depth r =>
    obtain ⟨_,k,_⟩ := m
    exact .inr ⟨k.deep,k.above⟩

lemma tiny_delta (bg : Physical.Background) {err : ℝ} (h : 0 < err) :
    dTree bg err < 1/100 := by
  apply (dTree_lt_star bg h).trans
  unfold deltaStar
  have r := lam_small bg
  norm_num at r
  linarith only [r]

lemma strong (b : PrefixOK P ch C₀) (k : Specified P e) :
    P.N^(8/25:ℝ) ≤ P.G.w e := by
  rcases k with k|⟨k,m⟩
  · refine le_trans ?_ (P.G.fuse_weight P.L (P.sizes b.stop) (P.binary_fuse k))
    change P.N ^ (8/25:ℝ) ≤ P.N ^ (1/3-5*P.L.nu)
    rw [nu_eq b]
    exact Real.rpow_le_rpow_of_exponent_le P.one (by linarith only [nu_cost bg])
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos P.nn P.L.chi)).mp
  refine le_trans ?_ ((P.boosted_mass b.stop k).trans
    (mul_le_mul_of_nonneg_right P.boost_bound (P.G.ww _).le))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg P.nn.le _) m.le 2) P.nn.le)
  rw [←Real.rpow_add P.nn,←Real.rpow_mul_natCast P.nn.le,mul_comm P.N,←Real.rpow_add_one P.nn.ne']
  apply Real.rpow_le_rpow_of_exponent_le P.one
  push_cast
  have r := P.L.chi_le_ten_neg4
  norm_num at r
  linarith only [r]

end
end NewtonI.Coarse.Single

