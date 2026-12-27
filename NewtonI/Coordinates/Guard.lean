import NewtonI.Coordinates.Base
import CoulombR3.Section3.CoordinatesOrdFee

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

section
open Sync Reduction.Blocks PinMoment Layout
variable {P Q : Trial A} {V : Set (Fin A.n)} {T : Twin P Q}
    {L : Layout V} {M : SimpleGraph V} {S R : Finset (Sym2 V)}
    {i j p q : V} {u t : ℝ} {x : R3} {d : V → ℕ}

/-- Every ancestor block of a member is still present. -/
structure Closed (L : Layout V) (M : SimpleGraph V) (R : Set V) : Prop where
  blocks : ∀ ⦃v w⦄, M.Reachable v w → v ∈ R → w ∈ R
  parent : ∀ ⦃v w⦄, L.parent v = some w → v ∈ R → w ∈ R

variable {B : Set V}
lemma Closed.back (h : Closed L M B) (b : L.Below i j) (m : j ∈ B) : i ∈ B := by
  unfold Layout.Below at b
  induction b with
  | refl => exact m
  | tail _ p ih => exact ih (h.parent p m)

variable (o : L.Rooted M d) (fit : L.Fits (P.commonTime Q))
include o fit
lemma Closed.vanish (h : Closed L M B) (no : i ∉ B) (mem : j ∈ B)
    (hu : u ∈ P.commonSet Q) (x : R3) (ht : t ∈ P.commonSet Q) :
    L.column T.ha (T.ref M) u i x t j = 0 := by
  by_contra ne
  obtain ⟨v,w,f⟩ := o.descendant fit (T.ref_reg o fit) (T.isolated M) hu i x ht ne
  exact no (h.blocks w.symm (h.back f mem))

omit o fit in
lemma pile_zero (T : Twin P Q) (v : Seg (P.commonTime Q)) (z : CoulombR3.Section2.Particles.State A.n)
    (sup : ∀ e ∈ R, ∀ j ∈ e, j ∈ B) (silent : ∀ j ∈ B, z j = 0) :
    boost (T.pile R) v z = 0 := by
  funext j
  by_cases h : j ∈ V
  · let i : V := ⟨j,h⟩
    change boost (T.pile R) v z i = 0
    rw [boost_on,T.pile_val]
    have t : ∀ k : V, s(i,k) ∈ R → CoulombR3.Section2.Particles.diff z i k = 0 := by
      intro k g
      rw [CoulombR3.Section2.Particles.diff,silent i (sup _ g i (Sym2.mem_mk_left ..)),
        silent k (sup _ g k (Sym2.mem_mk_right ..)),sub_self]
    rw [Finset.sum_eq_zero]
    · rfl
    intro k _
    split
    · rename_i m; rw [t k m,map_zero]
    rfl
  exact boost_off _ _ _ h

lemma Closed.equal (h : Closed L M B) (no : i ∉ B)
    (sup : ∀ e ∈ R, ∀ j ∈ e, j ∈ B) (dis : Disjoint (edges M) R)
    (reg : (L.matrix T.ha (T.base (edges M ∪ R))).det ≠ 0)
    (hu : u ∈ P.commonSet Q) (x : R3) (ht : t ∈ P.commonSet Q) :
    L.column T.ha (T.base (edges M ∪ R)) u i x t = L.column T.ha (T.ref M) u i x t := by
  let A := T.base (edges M ∪ R)
  have eq : CoulombR3.Section3.Coordinates.stage A (boost (T.pile R)) (-1) = T.ref M := by
    unfold A
    rw [CoulombR3.Section3.Coordinates.stage,T.extend _ _ dis]
    apply ContinuousMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    change T.ref M v z + boost (T.pile R) v z + (-1:ℝ) • boost (T.pile R) v z = T.ref M v z
    rw [neg_smul,one_smul,add_neg_cancel_right]
  have ok : (L.matrix T.ha (CoulombR3.Section3.Coordinates.stage A (boost (T.pile R)) (-1))).det ≠ 0 := by
    rw [eq]; exact T.ref_reg o fit
  have g := L.resolvent_formula T.ha A (boost (T.pile R)) fit reg (-1) ok (fire i x) ht hu
  rw [eq] at g
  symm
  apply sub_eq_zero.mp
  refine g.trans ?_
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro v hv
  rw [at_curve T.ha _ hv]
  have zero := pile_zero T ⟨v,hv⟩ (L.column T.ha (T.ref M) u i x v) sup
    (fun _ j => h.vanish o fit no j hu x hv)
  unfold Layout.column at zero
  rw [zero,smul_zero,map_zero]
end

section
open Sync Reduction.Blocks PinMoment Layout
variable {P Q : Trial A} {V : Set (Fin A.n)} {T : Twin P Q}
    {L : Layout V} {M : SimpleGraph V} {S R : Finset (Sym2 V)}
    {i j p q : V} {u t : ℝ} {x : R3} {d : V → ℕ}

def Stops (L : Layout V) (M : SimpleGraph V) (i j : V) :=
  (∃ B, Closed L M B ∧ i ∉ B ∧ j ∈ B) ∨
  (∃ k l, M.Reachable i k ∧ M.Reachable j l ∧ L.Link k l (L.anchor i) ∧ L.anchor i = L.anchor j)

def Guard (L : Layout V) (M : SimpleGraph V) (R : Finset (Sym2 V)) (e : Sym2 V) :=
  (∃ B, Closed L M B ∧ (∀ i ∈ e, i ∉ B) ∧ (∀ f ∈ R, ∀ j ∈ f, j ∈ B)) ∧
    ∀ i j, s(i,j) = e → Stops L M i j

variable (o : L.Rooted M d) (fit : L.Fits (P.commonTime Q))
include o fit

lemma Stops.zero (h : Stops L M i j) (hu : u ∈ P.commonSet Q) (x : R3) :
    pos j (L.column T.ha (T.ref M) u i x u) = 0 := by
  rcases h with ⟨B,h,z,m⟩ | ⟨k,l,h,k',link,e⟩
  · have y := h.vanish (T:=T) o fit z m hu x hu
    exact congrArg Prod.fst y
  apply entry_position (T.isolated M) i j u x (link.valid fit) hu
  have reg := T.ref_reg o fit
  have z := o.anchor_zero fit reg (T.isolated M) hu i x (show M.Reachable i i from .rfl)
  intro v hv
  have y := o.together fit reg (k'.symm.trans hv) u i x
  rw [← o.anchor k',← e] at y
  rw [← y,← link.anchor_eq fit reg u i x]
  exact z k h

lemma Guard.silent {e : Sym2 V} (g : Guard L M R e) (dis : Disjoint (edges M) R)
    (reg : (L.matrix T.ha (T.base (edges M ∪ R))).det ≠ 0)
    (eq : s(p,q) = e) : L.Silent T.ha (T.base (edges M ∪ R)) p q := by
  subst e
  obtain ⟨⟨B,c,no,sup⟩,f⟩ := g
  intro u hu i hi x
  have a := Ioo_subset_Icc_self hu.1
  rw [c.equal o fit (no i (Sym2.mem_iff.mpr hi)) sup dis reg a x a,sep,sub_apply]
  rcases hi with rfl|rfl
  · rw [o.instant fit (T.ref_reg o fit) (T.isolated M) a i x .rfl,(f i q rfl).zero o fit a x,sub_self]
  rw [o.instant fit (T.ref_reg o fit) (T.isolated M) a i x .rfl,
    (f i p Sym2.eq_swap).zero o fit a x,sub_self]
end
end
end NewtonI.Coordinates
