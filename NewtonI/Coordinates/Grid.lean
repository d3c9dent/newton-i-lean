import NewtonI.Coordinates.Field
import CoulombR3.Section3.CoordinatesLevels
import NewtonI.Diagonal.Proposition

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
variable {n : ℕ} {x y : State n} {a : ℝ}
open CoulombR3.Section3.Coordinates
open NewtonI.Physical NewtonI.Particles
open Sync Reduction.Blocks
variable {A : Cover.Family} {P Q : Trial A} {V : Set (Fin A.n)}

open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {T : Twin P Q} {H : Full A.n} {τ : CoulombR3.Section3.Pins.Times A.n}
  {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
  {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3}

def depth {V : Set (Fin A.n)} (d : V → ℕ) (i : Fin A.n) := if h : i ∈ V then d ⟨i,h⟩ else 0

@[simp] lemma depth_eq {V : Set (Fin A.n)} (d : V → ℕ) (i : V) : depth d i = d i :=
  dite_eq_left i.property

structure Grid (T : Twin P Q) (H : Full A.n) (L : Layout H.verts)
    (M : SimpleGraph H.verts) (d : H.verts → ℕ) (τ : CoulombR3.Section3.Pins.Times A.n) (C B ε ν : ℝ) : Prop where
  rooted : L.Rooted M d
  fit : L.Fits (P.commonTime Q)
  bound : P.commonTime Q ≤ B
  tracks : Pins.Tracks H B τ C
  move : ∀ ⦃i j⦄, L.parent i = some j → H.Adj j i
  stamp : ∀ ⦃i j⦄, L.parent i = some j → ¬ M.Adj i j → L.anchor i = PinMoment.pin (τ s(j.val,i.val))
  prop : Propagation H (P.commonTime Q) ((C+2)*B) A.n ε ν T.kE (P.markedPassage Q ν)
  pairs : ∀ {j l : H.verts}, M.Adj j l → ∀ (r : Trip (P.commonTime Q)) (z : State A.n),
    ‖step T.ha (T.ref M) r.dst r.src z j‖ ≤ (A.n:ℝ)^(6*ε+3*ν) * max ‖z j‖ ‖z l‖

def rz (T : Twin P Q) (L : Layout H.verts) (M : SimpleGraph H.verts)
    (u : ℝ) (i : H.verts) (x : R3) := L.column T.ha (T.ref M) u i x

namespace Grid
variable (g : Grid T H L M d τ C B ε ν)
include g

lemma shape (j : H.verts) : L.anchor j ∈ P.commonSet Q := ⟨le_max_right ..,g.fit j⟩

lemma origin (hu : u ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) (i : H.verts) (x : R3)
    (a : ∀ q, ¬ M.Adj i q) :
    Moves H T.field i ⟨u,t,hu,ht⟩ (jumpSign (L.anchor i) t u • ((0:R3),x))
      (rz T L M u i x t i) := by
  intro R r
  have b := g.rooted.cross g.fit (T.ref_reg g.rooted g.fit) (T.isolated M) hu i x
    (show M.Reachable i i from .rfl) ht
  unfold rz
  rw [b,map_smul,T.single_step M i a r,fire_apply,ite_eq_left rfl]

lemma child (hu : u ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) (i : H.verts) (x : R3)
    (a : ∀ q, ¬ M.Adj j q) (ne : j ≠ i) (e : L.parent j = some p) :
    Moves H T.field j ⟨L.anchor j,t,g.shape j,ht⟩ (rz T L M u i x (L.anchor j) p)
      (rz T L M u i x t j) := by
  intro R r
  have b : ¬ M.Reachable j i := fun c => (pair_reach g.rooted.mt c).elim ne (a _)
  have eq := g.rooted.copy g.fit (T.ref_reg g.rooted g.fit) (M:=M) (j:=j) .rfl e u i x
  have z := Layout.without (L:=L) (ha:=T.ha) (T.isolated M) i j b u x (g.shape j) ht hu
  unfold rz
  rw [z,T.single_step M j a r,eq]

lemma no_entry (hu : u ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q) (i : H.verts) (x : R3)
    (a : ∀ q, ¬ M.Adj j q) (ne : j ≠ i) (e : L.parent j = none) :
    rz T L M u i x t j = 0 := by
  have b : ¬ M.Reachable j i := fun c => (pair_reach g.rooted.mt c).elim ne (a _)
  have reg := T.ref_reg g.rooted g.fit
  have z := Layout.without (L:=L) (ha:=T.ha) (T.isolated M) i j b u x (g.shape j) ht hu
  unfold rz
  rw [z]
  apply (T.isolated M).zero_step _ T.ha ht (g.shape j) j .rfl
  intro l h
  rw [← g.rooted.together g.fit reg h]
  exact (L.root e _).symm.trans (L.measurements T.ha _ g.fit reg _ _ j)

end Grid

open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {T : Twin P Q} {H : Full A.n} {τ : CoulombR3.Section3.Pins.Times A.n}
  {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
  {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3}

namespace Grid
variable (g : Grid T H L M d τ C B ε ν)
include g

variable {k : ℕ} {R : ℝ} {y : PhasePoint}


theorem singleton (hu : u ∈ P.commonSet Q) (i : H.verts) (hx : ‖x‖ ≤ 1) (hr : 1 ≤ R)
    (hp : ∀ l, Layout.paired M l → (past M d l).card ≤ k →
       ∀ s ∈ P.commonSet Q, ‖rz T L M u i x s l‖ ≤ R)
    (a : ∀ q, ¬ M.Adj j q) (l : (past M d j).card ≤ k)
    (ht : t ∈ P.commonSet Q) (r : Relay H τ (depth d) T.field (P.commonTime Q) j t (rz T L M u i x t j) y) :
    ‖y‖ ≤ (A.n:ℝ)^(6*ε)*R := by
  have nn : 0 ≤ (A.n:ℝ)^(6*ε) := by positivity
  induction h : d j using Nat.strong_induction_on generalizing j t with
  | ind w ih =>
    by_cases same : j = i
    · subst j
      apply (r.bound hu ht (g.origin hu ht i x a) g.tracks g.bound g.prop T.raw).trans
      apply mul_le_mul_of_nonneg_left _ nn
      rw [norm_smul,Real.norm_eq_abs,Prod.norm_def,norm_zero]
      exact (mul_le_of_le_one_left (by positivity) (jump_unit ..)).trans ((max_le zero_le_one hx).trans hr)
    cases e : L.parent j with
    | none =>
      have m : Moves H T.field j ⟨t,t,ht,ht⟩ 0 (rz T L M u i x t j) :=
        fun R _ => (map_zero R).trans (g.no_entry hu ht i x a same e).symm
      apply (r.bound ht ht m g.tracks g.bound g.prop T.raw).trans
      rw [norm_zero]
      exact mul_le_mul_of_nonneg_left (zero_le_one.trans hr) nn
    | some p =>
      have m := g.child hu ht i x a same e
      have lt := g.rooted.ord _ _ e
      have pk := (Finset.card_le_card (past_mono M lt.le)).trans l
      by_cases b : Layout.paired M p
      · exact (r.bound (g.shape j) ht m g.tracks g.bound g.prop T.raw).trans
          (mul_le_mul_of_nonneg_left (hp p b pk _ (g.shape j)) nn)
      have f := r.prepend (g.shape j) ht m (g.move e) (by simpa using lt) (g.stamp e (a p))
      exact ih (d p) (lt.trans_eq h) (fun q h => b ⟨q,h⟩) pk (g.shape j) f rfl

lemma all_blocks (hu : u ∈ P.commonSet Q) (i : H.verts) (hx : ‖x‖ ≤ 1) (hr : 1 ≤ R)
    (hs : 1 ≤ (A.n:ℝ)^(6*ε))
    (hp : ∀ l, Layout.paired M l → (past M d l).card ≤ k →
       ∀ s ∈ P.commonSet Q, ‖rz T L M u i x s l‖ ≤ R)
    (j : H.verts) (l : (past M d j).card ≤ k) (ht : t ∈ P.commonSet Q) :
    ‖rz T L M u i x t j‖ ≤ (A.n:ℝ)^(6*ε)*R := by
  by_cases b : Layout.paired M j
  · exact (hp _ b l _ ht).trans (le_mul_of_one_le_left (zero_le_one.trans hr) hs)
  exact g.singleton hu i hx hr hp (fun q h => b ⟨q,h⟩) l ht (Relay.id j.property ht _ _ _ _)
end Grid

open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {T : Twin P Q} {H : Full A.n} {τ : CoulombR3.Section3.Pins.Times A.n}
  {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
  {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3}

lemma double_bound (i j : Fin A.n) (z : State A.n) :
    ‖Twin.double i j z‖ = max ‖z i‖ ‖z j‖ := by
  change ‖(((z i).1,(z j).1),((z i).2,(z j).2))‖ = _
  simp only [Prod.norm_def]
  exact max_max_max_comm .. 

namespace Grid
variable (g : Grid T H L M d τ C B ε ν)
include g

lemma block_step (h : M.Adj j l) (r : Trip (P.commonTime Q)) (z : State A.n) :
    ‖step T.ha (T.ref M) r.dst r.src z j‖ ≤ (A.n:ℝ)^(6*ε+3*ν) * max ‖z j‖ ‖z l‖ := by
  exact g.pairs h r z

lemma block_direct (hu : u ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (h : M.Adj j l) (same : M.Reachable i j) (hx : ‖x‖ ≤ 1) :
    ‖rz T L M u i x t j‖ ≤ (A.n:ℝ)^(6*ε+3*ν) := by
  have reg := T.ref_reg g.rooted g.fit
  unfold rz
  rw [g.rooted.cross g.fit reg (T.isolated M) hu i x same ht,norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) (jump_unit ..)).trans
  apply (g.block_step h ⟨u,t,hu,ht⟩ (fire i x)).trans
  have f (v : H.verts) : ‖fire i x v‖ ≤ 1 :=
    (norm_le_pi_norm _ v.val).trans ((norm_fire ..).trans hx)
  exact mul_le_of_le_one_right (by positivity) (max_le (f j) (f l))

lemma block_copy (hu : u ∈ P.commonSet Q) (ht : t ∈ P.commonSet Q)
    (h : M.Adj j l) (ne : ¬M.Reachable i j) (x : R3) :
    ‖rz T L M u i x t j‖ ≤ (A.n:ℝ)^(6*ε+3*ν)*‖rz T L M u i x (L.anchor j) j‖ := by
  have reg := T.ref_reg g.rooted g.fit
  unfold rz
  rw [Layout.without (T.isolated M) i j (fun r => ne r.symm) u x (g.shape j) ht hu]
  have b := g.block_step h ⟨L.anchor j,t,g.shape j,ht⟩ (L.column T.ha (T.ref M) u i x (L.anchor j))
  rw [← g.rooted.together g.fit reg h.reachable,max_self] at b
  exact b

end Grid

open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {T : Twin P Q} {H : Full A.n} {τ : CoulombR3.Section3.Pins.Times A.n}
  {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
  {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3}

namespace Grid
variable (g : Grid T H L M d τ C B ε ν)
include g

variable {k : ℕ} {R : ℝ} {y : PhasePoint}


theorem paired_bound (hu : u ∈ P.commonSet Q) (i : H.verts) (hx : ‖x‖ ≤ 1)
    (hs : 1 ≤ (A.n:ℝ)^(6*ε)) (hb : 1 ≤ (A.n:ℝ)^(6*ε+3*ν))
    (k : ℕ) (j : H.verts) (a : Layout.paired M j) (l : (past M d j).card ≤ k)
    (t : ℝ) (ht : t ∈ P.commonSet Q) :
    ‖rz T L M u i x t j‖ ≤ ((A.n:ℝ)^(6*ε) * (A.n:ℝ)^(6*ε+3*ν))^k := by
  let S := (A.n:ℝ)^(6*ε)
  let R := (A.n:ℝ)^(6*ε+3*ν)
  have sp : 0 < S := zero_lt_one.trans_le hs
  have rp : 0 < R := zero_lt_one.trans_le hb
  have c : 1 ≤ S*R := one_le_mul_of_one_le_of_one_le hs hb
  induction k generalizing j t with
  | zero => exact ((past_pos d a).not_ge l).elim
  | succ k ih =>
    obtain ⟨b,h⟩ := a
    have hi : 1 ≤ (S*R)^k := one_le_pow₀ c
    rw [pow_succ]
    by_cases s : M.Reachable i j
    · apply (g.block_direct hu ht h s hx).trans
      exact (le_mul_of_one_le_left rp.le hs).trans (le_mul_of_one_le_left (by positivity) hi)
    apply (g.block_copy hu ht h s x).trans
    rw [show (S*R)^k * (S*R) = R * (S*(S*R)^k) by ring]
    apply mul_le_mul_of_nonneg_left _ rp.le
    have reg := T.ref_reg g.rooted g.fit
    by_cases v : Shut M j (L.column T.ha (T.ref M) u i x (L.anchor j))
    · unfold rz; rw [v _ .rfl,norm_zero]; positivity
    obtain ⟨q,p,m,r,_,e,_⟩ := g.rooted.predecessor g.fit reg u i x v
    have less := (g.rooted.past_lt ⟨b,h⟩ m r e).trans_le l
    unfold rz
    rw [g.rooted.copy g.fit reg r.symm e]
    exact g.all_blocks hu i hx hi hs ih p (Nat.le_of_lt_succ less) (g.shape j)

theorem Gzero {G : ℕ} (h : (edges M).card ≤ G) (he : 0 ≤ ε) (hv : 0 ≤ ν) :
    L.Bound T.ha (T.ref M) ((A.n:ℝ)^(100*((G:ℝ)+1)*(ε+ν))) := by
  have n3 := P.thre
  have hn : 1 ≤ (A.n:ℝ) := by exact_mod_cast (show 1 ≤ A.n by omega)
  have s : 1 ≤ (A.n:ℝ)^(6*ε) := Real.one_le_rpow hn (by positivity)
  have b : 1 ≤ (A.n:ℝ)^(6*ε+3*ν) := Real.one_le_rpow hn (by positivity)
  refine ⟨by positivity,?_⟩
  intro u hu i x hx t ht j
  have m := Ioo_subset_Icc_self hu.1
  apply reference_response_bound (G:=G) (C_dup:=1) hn he hv (Real.one_le_rpow hn he)
  have e := g.all_blocks m i hx (one_le_pow₀ (n:=G) (one_le_mul_of_one_le_of_one_le s b)) s
    (g.paired_bound m i hx s b G) j ((full_past M d j).trans h) ht
  exact e.trans_eq (by rw [mul_pow,pow_succ];ring)

end Grid
end
end NewtonI.Coordinates
