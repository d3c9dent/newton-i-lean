import NewtonI.Coordinates.Sparse

open Set Filter MeasureTheory Function
open scoped Classical Topology ContDiff NNReal ENNReal Sym2
namespace NewtonI.Coordinates
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open CoulombR3.Section3.Diagonal NewtonI.Particles
open CoulombR3.Section3.Orbit hiding rhs_sub rhs_smooth rhs_jacobian rel defect_sub defect_inj
  track track_apply track_mem track_eq coeff coeff_val track_sub smooth_track smooth_fixed run
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 80000
variable {n : ℕ} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph PinMoment Physical.PinLedger Physical.SyncPin Timing
variable {bg : Background} {err C₀ : ℝ} {h : 0 < err} {ch : FixedChoice bg err h}
  {Mp : ℕ} {H : Full A.n} {p : PinLedger.Plan H}
  {l : List (Replay.Move H.verts)} {u : PairId A.n → ℝ} {t₀ : H.verts → ℝ}
variable {t : H.verts → ℝ} {i j : H.verts}
lemma point_far {R S : Trial A} {ν π : ℝ} {e : Edge A.n} (hm : 884736000 ≤ R.N ^ ν)
    (r : R.Stopped) (s : S.Stopped) (hr : R.passing e) (hs : S.passing e)
    (qr : R.N ^ (-(1/3:ℝ)+ν) ≤ R.G.Q e)
    (qs : S.N ^ (-(1/3:ℝ)+ν) ≤ S.G.Q e)
    (cr : |π - R.G.τ e| ≤ R.N ^ (-ν) / 16)
    (cs : |π - S.G.τ e| ≤ S.N ^ (-ν) / 16) :
    (∫ x in R.commonSet S \ R.pinWindow S (ν) π, |x - π| * R.kernel S e e x) ≤
      R.N ^ (-ν) := by
  let J := R.commonSet S ∩ {x | R.N ^ (-ν) / 8 ≤ |x-π|}
  have hJ : IsCompact J := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have sub : J ⊆ R.commonSet S := inter_subset_left
  have a := R.matched_far r hr qr hm cr (sub.trans (R.common_left S))
    hJ.measurableSet (fun _ hx => hx.2)
  have b := S.matched_far s hs qs hm cs (sub.trans (R.common_right S))
    hJ.measurableSet (fun _ hx => hx.2)
  have hsub : R.commonSet S \ R.pinWindow S (ν) π ⊆ J :=
    fun x hx => ⟨hx.1, (lt_of_not_ge (fun h : |x-π| ≤ R.N ^ (-ν) / 8 => hx.2 ⟨hx.1,h⟩)).le⟩
  have mono := setIntegral_mono_set ((R.pin_kernel_integrable S e π).mono_set sub)
    (Eventually.of_forall (fun x => mul_nonneg (abs_nonneg _) (R.kernel_nonneg S e e x)))
    (Eventually.of_forall (fun _ hx => hsub hx))
  exact mono.trans ((R.kernel_moment_le (e := e) S π hJ.measurableSet hJ
    (sub.trans (R.common_left S)) (sub.trans (R.common_right S))).trans
      ((mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (by rw [show S.N = R.N from rfl]; ring)))


structure Descent (P : Trial A) (ch : FixedChoice bg err h) (C₀ : ℝ) (H : Full A.n)
    (t : H.verts → ℝ) : Prop extends PrefixOK P ch C₀ where
  deep : P.DeepSet H
  same : ∀ i j, H.coe.Adj i j → t i = t j
  visit : ∀ i j, H.coe.Adj i j → ∃ hd : P.deep (P.label s(i.val,j.val)), t i ∈ P.traverse stop hd

lemma Descent.inside (x : Descent P ch C₀ H t) (i : H.verts) : t i ∈ P.P.J := by
  obtain ⟨j,m⟩ := x.deep.covers i i.property
  obtain ⟨q,z⟩ := x.visit i ⟨j,m.snd_mem⟩ m
  exact P.traverse_subset x.stop q z

lemma shrink_same_level {N u v d : ℝ} (n : 1 < N) (l : v ≤ u)
    (m : N^d * N^(-3*v+v/1000) ≤ N^(-v)/16) :
    N^d * N^(-3*u+u/1000) ≤ N^(-u)/16 := by
  have np : 0 < N := by linarith
  have r := mul_le_mul_of_nonneg_right m (Real.rpow_nonneg np.le (v-u))
  rw [div_mul_eq_mul_div] at r
  rw [← Real.rpow_add np (-v) (v-u),show -v+(v-u) = -u by ring,mul_assoc,← Real.rpow_add np (-3*v+v/1000) (v-u)] at r
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le n.le (by linarith)) (by positivity)) r

lemma Descent.measured (x : Descent P ch C₀ H t) (f : P.PinFacts bg 0)
    (a : H.coe.Adj i j) :
    let e := P.label s(i.val,j.val)
    P.passing e ∧ P.G.angle P.L e ∧ P.N ^ (-(1/3:ℝ)+nu bg) ≤ P.G.Q e ∧
      |t i - P.G.τ e| ≤ A.b^centrePow bg * P.G.h e ∧
      |t i - P.G.τ e| ≤ P.N^(-nu bg)/16 := by
  let e := P.label s(i.val,j.val)
  obtain ⟨q,z⟩ := x.visit i j a
  have ht := P.angular q
  have hv : P.L.nu = nu bg := by rw [Trial.L,x.choice]; rfl
  have hc : P.q.c ≤ 1/10 := by rw [x.choice]; exact cf_tenth bg h
  have floor : P.N ^ (-(1/3:ℝ)+nu bg) ≤ P.G.Q e := by
    apply le_trans _ (x.deep.highQ (show H.Adj i j from a))
    apply Real.rpow_le_rpow_of_exponent_le P.one
    have sm := lam_small bg
    norm_num at sm
    linarith only [nu_small bg,sm,hc]
  have u : 241 ≤ A.b^centrePow bg :=
    (show 241 ≤ A.b by linarith only [f.base]).trans
      (le_self_pow₀ A.b1 (by unfold centrePow; omega))
  have m : |t i - P.G.τ e| ≤ A.b^centrePow bg * P.G.h e := P.traverse_centre x.stop q z u
  refine ⟨q.1,ht,floor,m,?_⟩
  have w := (P.window x.stop ht (by rw [hv]; exact floor)).1
  change P.G.h e ≤ P.N^(-3*P.L.nu+P.L.nu/1000) at w
  rw [hv] at w
  exact m.trans ((mul_le_mul f.small w (P.G.hh e).le (Real.rpow_nonneg P.nn.le _)).trans
    (shrink_same_level P.G.N_one (pin_level_le bg 0) f.shrink))

end
end NewtonI.Coordinates

