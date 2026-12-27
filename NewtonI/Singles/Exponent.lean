import NewtonI.Singles.Front
import NewtonI.Plain.Save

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
open Pair hiding power
open Weights Passage NewtonI.Plain
open scoped NewtonI.Descent
variable {e : Edge A.n} {z : Sym2 (Fin A.n)} {i : Ed q}
  {X : Sample A.n → Trial A} {E : Set (Sample A.n)} {δ : ℝ} {σ : Arc.Parameters}

variable {t : Entry bg h₀ g H} {d : Badge A t} {h : Ed t.q} {u : Levels A.n}
  {x : TreeVolume.Times t.q} {Y : Type} [MeasurableSpace Y] {R : Y → Trial A} {q₀ : Settings}
open Coarse
open FirstEquality (power)
variable {Z : Pattern t.q → Set (TreeVolume.Config (Ed t.q))}
variable (b : Plate ch Mp C₀ C a δ t d h u Q Z)
variable {J : ℝ≥0∞} (f : Plain.Quote A.D.B ch Mp C₀ a J)
def mark (bg : Background) (err : ℝ) {n : ℕ} (u : Levels n) (g : ℕ) : ℝ :=
  -bonus bg err u + alpha bg * ((g:ℝ)-baseRank u)

lemma tiny_xi (bg : Background) (he : 0 < err) :
    xi bg err/8 ≤ lam bg ∧ xi bg err ≤ d0/8 := by
  have g := eps_zeta bg he
  have b := lam_small bg
  unfold zeta at g
  have w : 10 ^ (-8:ℤ) < d0/50 := by norm_num [d0]
  have q := xi_le_eps bg he
  constructor
  · linarith only [q,g,lam_pos bg]
  · norm_num [d0] at b ⊢
    linarith only [q,g,b]

lemma mark_bound (t : Entry bg h₀ g H) (u : Levels A.n) :
    mark bg err u g ≤ d0 / 50 := by
  have h : (g:ℝ) ≤ Gcut bg := by exact_mod_cast t.small.le
  have b : 0 ≤ bonus bg err u := by cases u <;> simp only [bonus]; exact (xi_pos bg h₀).le;exact le_rfl
  have p := alpha_pos bg
  have j := mul_le_mul_of_nonneg_left h p.le
  have a := alpha_coarse bg
  have y : 0 ≤ (zeta bg + 24 * lam bg) * (Gcut bg:ℝ) := by
    have := lam_pos bg;have := zeta_pos bg;positivity
  unfold mark
  linarith only [b,j,a,y,mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) (baseRank u))]

lemma card_exp (t : Entry bg h₀ g H) (u : Levels A.n) :
    mark bg err u g + baseExp t + 3*dg bg err/2 ≤ 1 + d0/4 := by
  have k := high_exp t
  have p : 0 ≤ 13*nu bg*(Gcut bg:ℝ) := by have := nu_pos bg; positivity
  have m := mul_le_mul_of_nonneg_right (tiny_xi bg h₀).1 (Nat.cast_nonneg (α:=ℝ) (slots t).card)
  unfold baseExp
  linarith only [k,p,m,mark_bound t u,show 0 < d0 by norm_num [d0]]

lemma winning (t : Entry bg h₀ g H) (u : Levels A.n) :
    mark bg err u g + baseExp t + (chargeExp bg err u + (gain t u + 3*dg bg err/2)) ≤
      -(3*df bg err/4) ∧
    mark bg err u g + baseExp t + 3*dg bg err/2 ≤ 2 := by
  have e := card_exp t u
  have d := dg_df bg h₀
  have k := (ledger_bound bg h₀).2.2
  have l := (tiny_xi bg h₀).2
  have p := df_pos bg h₀
  refine ⟨?_,by linarith only [e,show d0 ≤ 1 by norm_num [d0]]⟩
  unfold gain
  split
  · rename_i w
    have f := slots_rank t
    rw [w.1,zero_add] at f
    have a := mul_nonpos_of_nonneg_of_nonpos (alpha_pos bg).le
      (sub_nonpos.mpr ((Nat.cast_le (α:=ℝ)).mpr w.2))
    unfold mark baseExp
    rw [w.1,w.links,f,Nat.cast_zero]
    have r := w.2
    cases u <;> simp only [baseRank,chargeExp,bonus] at r a ⊢
    · have j : (g:ℝ) ≤ 1 := by exact_mod_cast r
      have y : xi bg err * g ≤ xi bg err := mul_le_of_le_one_right (xi_pos bg h₀).le j
      simp only [Nat.cast_one,zero_mul,mul_zero,add_zero,zero_add] at a ⊢
      linarith only [a,k,d,p,y]
    have j : (g:ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero r
    rw [j]
    linarith only [a,d,p]
  · cases u <;> simp only [chargeExp] <;> linarith only [e,k,l,p]

end
end NewtonI.Singles

