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
open Exterior Layout
variable {T : Twin P Q} {t : H.verts → ℝ} {i j : H.verts} {d : ℝ}

def absolute {n : ℕ} {V : Set (Fin n)} (t : V → ℝ) : Layout V := ⟨fun _ => none,t⟩

lemma absolute_roots : (absolute t).Rooted ⊥ (fun _ => 0) :=
  by constructor <;> simp [Earlier,absolute,Matching]

lemma absolute_zero {a : ℝ} {ha : 0 ≤ a}
    {D : Orbit.Path a (Op (CoulombR3.Section2.Particles.State A.n))}
    (f : (absolute t).Fits a) (g : ((absolute t).matrix ha D).det ≠ 0) (h : 0 ≤ t i)
    (u : ℝ) (l : H.verts) (x : R3) :
    (absolute t).column ha D u l x (t i) i = 0 := by
  have z := (absolute t).measurements ha D f g u (fire l x) i
  rw [Layout.root _ (v:=i) rfl,show (absolute t).anchor i = t i from max_eq_left h] at z
  exact z

lemma empty_edges : edges (⊥ : SimpleGraph H.verts) = ∅ := by
  ext e
  simp [edges_iff]

lemma reference_singleton {Y : ℝ} (fit : (absolute t).Fits (P.commonTime Q)) (y : 0 ≤ Y)
    (tr : ∀ i : H.verts, ∀ r : Trip (P.commonTime Q),
      ∃ F, Transfer r (cross H i) T.field F ∧ ‖F‖ ≤ Y) :
    (absolute t).Bound T.ha (T.ref (⊥ : SimpleGraph H.verts)) Y := by
  refine ⟨y,?_⟩
  intro u hu i x hx v hv j
  have he := Ioo_subset_Icc_self hu.1
  by_cases h : i = j
  · subst j
    have b := absolute_roots.cross fit (T.ref_reg absolute_roots fit) (T.isolated (⊥ : SimpleGraph H.verts)) he i x
      (show (⊥ : SimpleGraph H.verts).Reachable i i from .rfl) hv
    obtain ⟨F,f,z⟩ := tr i ⟨u,v,he,hv⟩
    rw [b,T.single_step ⊥ i (fun _ m => m.elim) f,fire_apply,ite_eq_left rfl,norm_smul,
      Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (jump_unit ..)).trans ?_
    have fx := F.le_of_opNorm_le z ((0:R3),x)
    simpa [Prod.norm_def,max_eq_right (norm_nonneg x)] using fx.trans (mul_le_of_le_one_right y
      (show ‖((0:R3),x)‖ ≤ 1 by simp [Prod.norm_def,hx]))
  have a : Closed (absolute t) ⊥ {j} := by
    refine ⟨?_,fun _ _ m => nomatch m⟩
    intro v w z e
    rcases pair_reach (absolute_roots (t:=t)).mt z with rfl|r
    · exact e
    exact r.elim
  have z := a.vanish (T:=T) absolute_roots fit (show i ∉ ({j} : Set H.verts) from h)
    (show j ∈ ({j} : Set H.verts) from rfl) he x hv
  rwa [z,norm_zero]

lemma deep_transfer (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (a : PrefixOK P ch C₀) (b : PrefixOK Q ch C₀)
    (hd : P.DeepSet H) (hd' : Q.DeepSet H) (i : H.verts) (r : Trip (P.commonTime Q)) :
    ∃ F, Transfer r (cross H i) (twin P Q).field F ∧ ‖F‖ ≤ P.N^(6*eps bg err) := by
  have wrd := a.word b s m
  have k := (p_diag_deep P Q bg h s.cutoff ch s.base m a.scale a.choice b.choice a.clock wrd
    wrd.left wrd.right wrd.tl wrd.tr wrd.cost a.star b.star hd hd'
    (s.base.graphs rfl P a.rankOK).2.1 (s.base.graphs rfl Q b.rankOK).2.1
    a.rankOK b.rankOK i i.property).1
  have d : r.duration ≤ Tdiag (diagTime bg Mp ch.B) bg.T := by
    apply le_trans _ (le_max_left _ _)
    rw [Trip.duration,abs_le]
    constructor <;> linarith only [r.left.1,r.left.2,r.right.1,r.right.2,P.common_short Q]
  obtain ⟨F,f,z⟩ := k (fun _ => r) (by simpa [totalTime] using d)
    (fun _ => (twin P Q).field) (fun _ _ => (twin P Q).raw _)
  have y := (z F f).2
  refine ⟨F i,f i (by simp),?_⟩
  simpa [ordered] using y

theorem absolute_start (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (a : PrefixOK P ch C₀) (b : PrefixOK Q ch C₀)
    (hd : P.DeepSet H) (hd' : Q.DeepSet H) (fit : (absolute t).Fits (P.commonTime Q)) :
    Ordered (twin P Q) H.verts (absolute t) ∅ (response bg 0 P.N) 0 := by
  have r := reference_singleton fit (Real.rpow_nonneg P.nn.le _) (deep_transfer s m a b hd hd')
  rw [← empty_edges (H:=H)]
  refine ⟨r.mono (Real.rpow_le_rpow_of_exponent_le P.one (s.tight.chi (Nat.zero_le _))),?_⟩
  rw [neg_zero,Real.exp_zero]
  exact ((twin P Q).ref_det absolute_roots fit).ge

end
end NewtonI.Coordinates

