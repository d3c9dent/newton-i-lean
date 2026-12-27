import NewtonI.Coordinates.Absolute
import NewtonI.Coordinates.DeepWindow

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
open Exterior Layout
variable {T : Twin P Q} {t : H.verts → ℝ} {i j : H.verts} {d : ℝ}

lemma Descent.fits (a : Descent P ch C₀ H t) (b : Descent Q ch C₀ H t) :
    (absolute t).Fits (P.commonTime Q) := fun i =>
  max_le (le_min (a.inside i).2 (b.inside i).2) (P.common_zero Q)

lemma Descent.exclusive (a : Descent P ch C₀ H t) : Exclusive (edges H.coe) := by
  intro i e he ie f hf jf
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp ie
  obtain ⟨k,rfl⟩ := Sym2.mem_iff_exists.mp jf
  have m : H.Adj i j := edges_iff.mp he
  have n : H.Adj i k := edges_iff.mp hf
  rw [show j = k from Subtype.ext (a.deep.matching i i.property _ _ m n)]

lemma deep_neighbor_one {e : Edge A.n} {π : ℝ}
    (a : PrefixOK P ch C₀) (ang : P.G.angle P.L e)
    (hq : P.N ^ (-(1/3:ℝ)+nu bg) ≤ P.G.Q e)
    (hc : |π-P.G.τ e| ≤ P.N^(-nu bg)/16)
    {U : Set ℝ} (sub : U ⊆ P.P.J) (near : ∀ x ∈ U, |x-π| ≤ P.N^(-nu bg)/8) :
    P.G.totalD e U ≤ P.N^(-10*(pinParam bg 0).chi) := by
  have q : P.L = testParams bg := by rw [Trial.L,a.choice]; rfl
  have hq' : P.N ^ (-(1/3:ℝ)+P.L.nu) ≤ P.G.Q e := by rw [q]; exact hq
  have sub' : U ⊆ P.G.window P.L e := by
    intro x hx
    rw [q]
    exact Trial.pin_contains (testParams bg) hc (sub hx) (near x hx)
  have b := (P.totalD_mono sub' measurableSet_Icc).trans
    (P.G.angular_window P.L (P.sizes a.stop) a.stop.tests ang hq').2.2
  refine b.trans (Real.rpow_le_rpow_of_exponent_le P.one ?_)
  rw [q]
  change -10*(pinLevels bg 0/1000) ≥ -10*(nu bg/1000)
  linarith only [pin_level_le bg 0]

lemma deep_near (a : Descent P ch C₀ H t) (b : Descent Q ch C₀ H t)
    (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n) (adj : H.coe.Adj i j) :
    Near (twin P Q) (testParams bg) i j (t i) (loadPrice bg A.b) (P.N^(-nu bg)) ∧
      (∫ v in PinMoment.window (testParams bg) A.n (P.commonTime Q) (t i),
        neighbors (twin P Q) s(i.val,j.val) v) ≤ incidentFee (pinParam bg 0) P.N := by
  let e := P.label s(i.val,j.val)
  have f := a.facts s m 0 (Nat.zero_le _)
  have g := b.facts s m 0 (Nat.zero_le _)
  obtain ⟨hp,ap,qp,cp,sp⟩ := a.measured f adj
  obtain ⟨hq,aq,qq,cq,sq⟩ := b.measured g adj
  have x := P.pin_mass_both Q bg f.matched f.base a.stop b.stop hp hq cp cq
  have y := point_far (f.margin.trans (Real.rpow_le_rpow_of_exponent_le P.one (pin_level_le bg 0)))
    a.stop b.stop hp hq qp qq sp sq
  refine ⟨⟨adj.ne,x.trans (load_price_ge (A:=A) bg A.b1),y,
    loads_of_passages f.matched f.base a.stop b.stop hp hq cp cq⟩,?_⟩
  let U := P.pinWindow Q (nu bg) (t i)
  have sub : U ⊆ P.commonSet Q := inter_subset_left
  have l := deep_neighbor_one a.toPrefixOK ap qp sp (sub.trans (P.common_left Q)) (fun _ v => v.2)
  have r := deep_neighbor_one b.toPrefixOK aq qq sq (sub.trans (P.common_right Q)) (fun _ v => v.2)
  have z := (P.adjacent_on_part Q e (P.pinWindow_meas Q _ _) sub).trans
    (mul_le_mul_of_nonneg_left (add_le_add l r) (by norm_num : (0:ℝ) ≤ 4))
  exact (neighbor_charge (twin P Q) _ sub).trans (z.trans_eq (by
    unfold incidentFee
    rw [show Q.N = P.N from rfl]; ring))

lemma pin_absolute {S U : Finset (Sym2 H.verts)} {p₀ : LocalTestParams} {r δ ρ Y : ℝ}
    (hr : |r| ≤ 1) (no : s(i,j) ∉ S) (yes : s(i,j) ∈ U)
    (fit : (absolute t).Fits (P.commonTime Q))
    (reg : ((absolute t).matrix T.ha (lastStage T S U r)).det ≠ 0)
    (y : (absolute t).Bound T.ha (lastStage T S U r) Y)
    (cb : (absolute t).Cost T.ha (lastStage T S U r) (T.feedback H.verts) 0 ρ Y)
    (ne : i ≠ j) (tie : t i = t j) (h : t i ∈ P.commonSet Q)
    (adj : (∫ x in PinMoment.window p₀ A.n (P.commonTime Q) (t i),
      neighbors T s(i.val,j.val) x) ≤ δ) :
    Pinned (absolute t) T p₀ S U i j (t i) r δ ρ Y := by
  refine ⟨h,fun u hu f => hu.2 ⟨i,(max_eq_left h.1).trans f.symm⟩,?_,?_⟩
  · intro u l x
    rw [absolute_zero fit reg h.1,tie,absolute_zero fit reg (tie ▸ h.1)]
  intro u hu l x hx q hq
  refine other_cost ne hr no yes (window_meas ..) inter_subset_left hq y.1 ?_
    ((absolute t).green_int_time T.ha _ u (fire l x)) adj ?_
  · exact fun v hv k => (norm_fst_le _).trans (y.2 u hu l x hx v hv k)
  simpa only [zero_add] using cb.column u hu l x hx

end
end NewtonI.Coordinates
