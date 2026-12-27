import CoulombR3.Section3.DiagonalJoint
import CoulombR3.Section3.DiagonalPrefix
open SimpleGraph MeasureTheory Set
open scoped ENNReal Classical
namespace CoulombR3.Section3.Diagonal
open Section1 Section2 Section2.Repeat Section2.Sync Section2.Reduction.Blocks
noncomputable section
set_option maxHeartbeats 3000000
variable {V : Type} [Fintype V]

open Exterior Filter

/-- The two assertions of p:diag. The norm is taken on the product phase
space. The transfer is the unique integral solution along its signed trip. -/
structure Propagation (H : Support V) (s T N ε ν : ℝ)
    (k : Kernel V) (joint : Sym2 V → Prop) : Prop where
  paths : ∀ {a b : V} {P : (⊤ : SimpleGraph V).Walk a b},
    P.IsPath → P.toSubgraph ≤ H →
    ∀ (I : V → Trip s), totalTime I P.support ≤ T →
    ∀ A : V → Field V R3, (∀ i ∈ P.support, Raw k s (cross H i) (A i)) →
    (∃ R : V → Op (R3 × R3), ∀ i ∈ P.support, Transfer (I i) (cross H i) (A i) (R i)) ∧
    ∀ R : V → Op (R3 × R3), (∀ i ∈ P.support, Transfer (I i) (cross H i) (A i) (R i)) →
      (ordered R P.support).det = 1 ∧ ‖ordered R P.support‖ ≤ N^(6*ε)
  pair : ∀ i j : V, H.Adj i j → joint s(i,j) →
    ∀ (I : Trip s) (A B : Field V R3), Raw k s (insert s(i,j) (cross H i)) A →
    Raw k s (insert s(j,i) (cross H j)) B →
    let J := jointSet H i j
    let M := jointField H i j A B
    (∃! R, Transfer I J M R) ∧ ∀ R, Transfer I J M R →
      R.det = 1 ∧ ‖R‖ ≤ N^(6*ε+3*ν)

theorem propagation {r : Rules V} {s T N ε ν : ℝ} {k : Kernel V} {joint : Sym2 V → Prop}
    (p : Uniform r s T N ε ν k joint) (bk : Limited k s) (hn : 0 ≤ N) (ht : s ≤ T) :
    Propagation r.H s T N ε ν k joint := by
  constructor
  · intro a b P u v I len A cfg
    exact path_norm p bk hn u v I len A cfg
  intro i j h m I A B cfg cfg'
  have dur : I.duration ≤ T := by
    unfold Trip.duration
    exact abs_sub_le_iff.mpr ⟨by linarith [I.left.1,I.right.2],by linarith [I.left.2,I.right.1]⟩
  exact joint_norm p bk hn h m I dur cfg cfg'

theorem proposition_3_3_diag (B : ExtendedBackground) (p : LocalTestParams)
    {K : ℕ} {δ α ε ζ : ℝ} (hk : 10 ≤ K) (hd : 0 < δ) (hu : δ < 1/10)
    (ha : 0 < α) (he : 0 < ε) (he1 : ε ≤ 1) (hz : 2*ε < ζ)
    {β γ C c : ℝ} (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20) (hC : 0 < C) (hc : 0 < c) :
    let g := firstRank (K:=K) (by omega) δ (-30)
    let R := firstRank (K:=K) (by omega) δ (-64)
    α*(R:ℝ) < 1 → ∀ᶠ Z : ℝ in atTop, ∀ d : ℝ, 0 < d → ∀ C₉ : ℝ, 1 ≤ C₉ →
    ∃ Amax : ℝ, 0 < Amax ∧ ∀ A : ℝ, 0 < A → A ≤ Amax → ∀ᶠ n : ℕ in atTop,
    ∀ (hn : 3 ≤ n) (P Q : GroupSystem n) (hp : Prefix B p β γ C A c P)
      (hq : Prefix B p β γ C A c Q) (F : Finset (Sym2 (Fin n))) (H : Full n),
      let f := labels hn (prefix_info hp).1
      let v := labels hn (prefix_info hq).1
      let N := (n:ℝ)
      let s := min P.t₁ Q.t₁
      Selected K g R δ α ε ζ d Z N F H (total B A f) (stamps B A f) →
      Selected K g R δ α ε ζ d Z N F H (total B A v) (stamps B A v) →
      Propagation H s (C₉*B.T) N ε p.nu (kernels f v) (eligible f v p.nu) := by
  intro g R ar
  filter_upwards [physical_elapsed B p hk hd hu ha he he1 hz hβ hβγ hγ hC hc ar] with Z haveZ
  intro d dp C₉ h₉
  have bp := B.hT
  have cap : B.T ≤ C₉*B.T := le_mul_of_one_le_left bp.le h₉
  obtain ⟨Amax,mp,spec⟩ := haveZ d dp (C₉*B.T) (bp.trans_le cap)
  refine ⟨Amax,mp,?_⟩
  intro A ap au
  filter_upwards [spec A ap au] with n pn
  intro hn P Q hp hq F H f v N s sel sel'
  refine propagation (r:=⟨H,F,∅,⌈d*Real.log N⌉₊,0,K,g,δ⟩) ?_
    (physical_bounded hn hp hq) (Nat.cast_nonneg n)
    ((min_le_left ..).trans ((prefix_info hp).2.2.2.trans cap))
  intro a b path J tr
  exact pn hn P Q hp hq F H sel sel' tr


end
end CoulombR3.Section3.Diagonal
