import NewtonI.Outside.Move
import NewtonI.Outside.RankAgree
import NewtonI.Outside.RankMargin

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

namespace Scheme
variable (A : Scheme V) {ret : Bool} {z : ℝ≥0∞}

local notation "rk" => CoulombR3.Section3.exteriorRank

def relative (ret : Bool) := ret && !A.deep
def root (ret : Bool) := if A.relative ret then A.r.H else ⊥
def index (ret : Bool) (H : Support V) := rk A.r.F (A.root ret ⊔ H)
/-- Common return rank uses `gmin + extra`; position and deep ranks stay exterior. -/
def haltRank (ret : Bool) (H : Support V) :=
  if A.relative ret then A.gmin + NewtonI.Append.extra A.r.F A.r.H H
  else rk A.r.F H
def cutoff (ret : Bool) (j : ℕ) :=
  if A.relative ret then rankThreshold A.r.K A.r.δ j ≤ -60 else A.r.g ≤ j

/-- A stop is tested immediately after each real step, including a
placeholder for a binary just left in the backwards expansion. -/
def live (ret : Bool) (E : Edges V l) (W : FullWalk V n) :=
  (Set.range E).ncard < A.r.n ∧ count A.r.reg E < A.r.M ∧
    ¬ A.cutoff ret (A.haltRank ret W.support)
/-- Selected returns keep enough rank room for every base rank below `G`. -/
def CommonRoom (ret : Bool) (D : Support V) (R : ℕ) : Prop :=
  A.relative ret = true →
    NewtonI.Append.extra A.r.F A.r.H D + A.r.g ≤ R

def fits (ret : Bool) (E : Edges V l) (W : FullWalk V n) (R : ℕ) :=
  (Set.range E).ncard ≤ A.r.n ∧ count A.r.reg E ≤ A.r.M ∧
    A.index ret W.support ≤ R ∧ A.CommonRoom ret W.support R

structure Limits (R : ℕ) : Prop where
  n : 0 < A.r.n
  M : 0 < A.r.M
  hk : 10 ≤ A.r.K
  hd : 0 < A.r.δ
  hu : A.r.δ < 1/10
  g : A.r.g = firstRank (K:=A.r.K) (by have := hk; omega) A.r.δ (-30)
  rank : R = firstRank (K:=A.r.K) (by have := hk; omega) A.r.δ (-64)
  small : A.deep = false → rk A.r.F A.r.H < A.r.g
  base : A.gmin ≤ rk A.r.F A.r.H

omit [Fintype V] in
lemma extra_bot : NewtonI.Append.extra A.r.F A.r.H (⊥ : Support V) = 0 := by
  have h₁ : rk A.r.F (⊥ : Support V) = 1 := by simp [CoulombR3.Section3.exteriorRank]
  simp [NewtonI.Append.extra, h₁]

namespace Limits
variable {A} (h : A.Limits R)
include h

omit [Fintype V] in
lemma range : A.r.K < A.r.g ∧ 100 ≤ R ∧ 4*A.r.g ≤ R := by
  rw [h.rank,h.g]
  exact rank_range29 h.hk h.hd h.hu

/-- If the common stop has not fired, the next rank increment of size 4
still fits under `R`. -/
lemma slack (D : Support V) (hc : ¬ A.cutoff ret (A.haltRank ret D))
    (hsplit : A.relative ret = true →
      D = ⊥ ∨ A.index ret D =
        rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H D) :
    A.index ret D + 4 ≤ R := by
  by_cases hr : A.relative ret = true
  · have hd : A.deep = false := by
      simpa [relative] using (Bool.and_eq_true_iff.mp hr).2
    have hsmall := h.small hd
    have hbase := h.base
    have hG : A.r.g = firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-30) := h.g
    have hR : R = firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-64) := h.rank
    have hmargin := J60_add_G_add_four_le_R h.hk h.hd h.hu
    have hJ : firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ =
        firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-60) := rfl
    simp [cutoff, haltRank, hr] at hc
    have hlt : A.gmin + NewtonI.Append.extra A.r.F A.r.H D <
        firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ := by
      by_contra! hle
      have anti := rankThreshold_strictAnti h.hk h.hd h.hu
      have hcut : rankThreshold A.r.K A.r.δ
          (firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ) ≤ -60 :=
        (first_spec (K := A.r.K) (by have := h.hk; omega) A.r.δ (-60)).1
      have : rankThreshold A.r.K A.r.δ
          (A.gmin + NewtonI.Append.extra A.r.F A.r.H D) ≤
          rankThreshold A.r.K A.r.δ
            (firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ) :=
        anti.antitone hle
      exact (not_le_of_gt hc) (this.trans hcut)
    rcases hsplit hr with hbot | hidx
    · subst hbot
      have : A.index ret (⊥ : Support V) = rk A.r.F A.r.H := by
        simp [index, root, hr]
      rw [this]
      have : rk A.r.F A.r.H + 4 ≤ A.r.g + 3 := by omega
      have : A.r.g + 3 ≤ 4 * A.r.g := by
        have := h.range.1
        omega
      exact le_trans (by omega) (le_trans this h.range.2.2)
    · rw [hidx]
      have hgap : rk A.r.F A.r.H - A.gmin ≤ A.r.g - 1 - A.gmin := by omega
      have : rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H D + 4 ≤
          A.r.g + firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ + 2 := by
        omega
      have hleR : A.r.g + firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ + 2 ≤ R := by
        have := hmargin
        rw [← hG, ← hR] at this
        omega
      omega
  · have hidx : A.index ret D = rk A.r.F D := by
      simp [index, root, hr]
    have hhalt : A.haltRank ret D = rk A.r.F D := by
      simp [haltRank, hr]
    rw [hidx]
    rw [hhalt] at hc
    unfold cutoff at hc
    rw [ite_eq_right hr] at hc
    obtain ⟨_,_,gr⟩ := h.range
    have hh := h.hk
    have hg := h.range.1
    omega

lemma halt_lt_J60 (D : Support V) (hc : ¬ A.cutoff ret (A.haltRank ret D))
    (hr : A.relative ret = true) :
    A.gmin + NewtonI.Append.extra A.r.F A.r.H D <
      firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ := by
  simp [cutoff, haltRank, hr] at hc
  by_contra! hle
  have anti := rankThreshold_strictAnti h.hk h.hd h.hu
  have hcut : rankThreshold A.r.K A.r.δ
      (firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ) ≤ -60 :=
    (first_spec (K := A.r.K) (by have := h.hk; omega) A.r.δ (-60)).1
  have : rankThreshold A.r.K A.r.δ
      (A.gmin + NewtonI.Append.extra A.r.F A.r.H D) ≤
      rankThreshold A.r.K A.r.δ
        (firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ) :=
    anti.antitone hle
  exact (not_le_of_gt hc) (this.trans hcut)

/-- A real step raises the selected rank increment by at most 4. -/
lemma extra_step {U : Support V}
    (hr : A.relative ret = true)
    (he : A.index ret U ≤ A.index ret W.support + 4)
    (hsplitW : W.support = ⊥ ∨ A.index ret W.support =
      rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H W.support)
    (hsplitU : A.index ret U =
      rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H U) :
    NewtonI.Append.extra A.r.F A.r.H U ≤
      NewtonI.Append.extra A.r.F A.r.H W.support + 4 := by
  have hidxW : A.index ret W.support =
      rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H W.support := by
    rcases hsplitW with hbot | hidx
    · rw [hbot]
      have : A.index ret (⊥ : Support V) = rk A.r.F A.r.H := by
        simp [index, root, hr]
      rw [this, A.extra_bot, add_zero]
    · exact hidx
  rw [hsplitU, hidxW] at he
  omega

lemma CommonRoom_of_grow {U : FullWalk V m} (u : A.live ret E W)
    (he : A.index ret U.support ≤ A.index ret W.support + 4)
    (hsplitW : A.relative ret = true →
      W.support = ⊥ ∨ A.index ret W.support =
        rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H W.support)
    (hsplitU : A.relative ret = true →
      A.index ret U.support =
        rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H U.support) :
    A.CommonRoom ret U.support R := by
  intro hr
  have hstep := h.extra_step hr he (hsplitW hr) (hsplitU hr)
  have hlt := h.halt_lt_J60 W.support u.2.2 hr
  have hmargin := J60_add_G_add_four_le_R h.hk h.hd h.hu
  have hG : A.r.g = firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-30) := h.g
  have hR : R = firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-64) := h.rank
  have hle : NewtonI.Append.extra A.r.F A.r.H U.support ≤
      firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ + 3 := by
    omega
  have hsum : NewtonI.Append.extra A.r.F A.r.H U.support + A.r.g ≤
      firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ +
        firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-30) + 3 := by
    rw [← hG]
    omega
  have hRle : firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ +
      firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-30) + 3 ≤ R := by
    have := hmargin
    have hle4 : firstSixty (K := A.r.K) (by have := h.hk; omega) A.r.δ +
        firstRank (K := A.r.K) (by have := h.hk; omega) A.r.δ (-30) + 4 ≤ R := by
      simpa [← h.g, ← h.rank] using this
    omega
  exact le_trans hsum hRle

lemma grow {U : FullWalk V m} (u : A.live ret E W)
    (he : A.index ret U.support ≤ A.index ret W.support + 4)
    (hsplit : A.relative ret = true →
      W.support = ⊥ ∨ A.index ret W.support =
        rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H W.support)
    (hsplitU : A.relative ret = true →
      A.index ret U.support =
        rk A.r.F A.r.H + NewtonI.Append.extra A.r.F A.r.H U.support) :
    A.fits ret (Fin.cons e E : Edges V (l+1)) U R := by
  refine ⟨?_, (next_count _ _ _).trans u.2.1, he.trans (h.slack _ u.2.2 hsplit),
    h.CommonRoom_of_grow u he hsplit hsplitU⟩
  rw [Fin.range_cons]
  exact (Set.ncard_insert_le _ _).trans u.1

lemma initial (i : V) (ret : Bool) :
    A.live ret (Fin.elim0 : Edges V 0) (start i) := by
  have he : (start i).support = ⊥ := by
    ext <;> simp [ForceWalk.support]
  refine ⟨by simpa using h.n,(count_zero A.r.reg).trans_lt h.M,?_⟩
  rw [he]
  by_cases hp : A.relative ret = true
  · have hd : A.deep = false := by
      simpa [relative] using (Bool.and_eq_true_iff.mp hp).2
    have hh := h.small hd
    have hb := h.base
    simp only [haltRank, cutoff, ite_eq_left hp]
    rw [A.extra_bot, Nat.add_zero]
    refine not_le.mpr ?_
    have hlt : A.gmin < A.r.g := lt_of_le_of_lt hb hh
    have hGpos : 0 < A.r.g :=
      lt_of_le_of_lt (Nat.zero_le _) (lt_of_le_of_lt (Nat.zero_le A.gmin) hlt)
    have hk1 : 1 ≤ A.r.K := le_trans (by decide : (1 : ℕ) ≤ 10) h.hk
    have hpred : (-30 : ℝ) < rankThreshold A.r.K A.r.δ (A.r.g - 1) := by
      have hpos : 0 < firstRank (K := A.r.K) hk1 A.r.δ (-30) := by
        simpa [h.g] using hGpos
      have := (first_spec hk1 A.r.δ (-30)).2
        (firstRank (K := A.r.K) hk1 A.r.δ (-30) - 1) (Nat.sub_lt hpos (by decide))
      simpa [h.g] using this
    have anti := rankThreshold_strictAnti h.hk h.hd h.hu
    have hle : A.gmin ≤ A.r.g - 1 := Nat.le_sub_one_of_lt hlt
    have hanti : rankThreshold A.r.K A.r.δ (A.r.g - 1) ≤
        rankThreshold A.r.K A.r.δ A.gmin := anti.antitone hle
    linarith
  · have hh := h.range.1
    have hK := h.hk
    have h₁ : rk A.r.F (⊥ : Support V) = 1 := by
      simp [CoulombR3.Section3.exteriorRank]
    simp [haltRank, cutoff, hp, h₁]
    omega

end Limits
end Scheme

end
end NewtonI.Outside
