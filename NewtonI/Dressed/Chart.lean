import NewtonI.Secant.Lipschitz
import NewtonI.Dressed.Charges
import NewtonI.Mixed.Passage

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Physical.Trial
noncomputable section
set_option maxHeartbeats 950000

open Pair Weights Particles Prefix Passage CoulombR3.Section2
open scoped Classical Sym2
set_option maxRecDepth 3500
variable {A : Cover.Family} (R : Trial A) {e f : Edge A.n} {t u : ℝ} {i j : Fin A.n}
variable {C c B α ξ : ℝ}

open Tube Binary
variable (S : Trial A)

structure SameCell (e : Edge A.n) : Prop where
  left : R.P.tiny e
  right : S.P.tiny e
  key : A.key (R.seed e) = A.key (S.seed e)

lemma seed_eq_of_init {e : Edge A.n}
    (hl : R.P.x e.l = S.P.x e.l) (hr : R.P.x e.r = S.P.x e.r) :
    R.seed e = S.seed e := by
  funext i
  fin_cases i
  · exact hl
  · exact hr

lemma tiny_iff_of_init {e : Edge A.n}
    (hl : R.P.x e.l = S.P.x e.l) (hr : R.P.x e.r = S.P.x e.r) :
    R.P.tiny e ↔ S.P.tiny e := by
  change binary A.b R.P.x e.l e.r ↔ binary A.b S.P.x e.l e.r
  simp [binary, speedScale, CoulombR3.Section2.Particles.diff, relV, hl, hr]

lemma sameCell_of_init {e : Edge A.n}
    (hl : R.P.x e.l = S.P.x e.l) (hr : R.P.x e.r = S.P.x e.r)
    (hb : R.P.tiny e) : R.SameCell S e :=
  ⟨hb, (R.tiny_iff_of_init S hl hr).1 hb, by rw [R.seed_eq_of_init S hl hr]⟩

abbrev scaled (e : Edge A.n) := (R.P.actual e.l e.r).y
abbrev baseline (e : Edge A.n) := A.D.y (R.seed e)

lemma unscale (e : Edge A.n) (t : ℝ) : A.S • R.scaled e t = R.P.y e.l e.r t :=
  smul_inv_smul₀ A.D.hs.ne' _

lemma near_chart (s : R.Stopped) (hb : R.P.tiny e) (hc : S.P.tiny e)
    (he : A.key (R.seed e) = A.key (S.seed e)) (ht : t ∈ R.P.J) :
    ‖R.scaled e t-S.baseline e t‖ ≤ radius A.b := by
  let M := A.model _ (S.P.valid S.init hc)
  let U := R.P.actual e.l e.r
  have h₀ : U.gap M.ref 0 + R.ε/A.S ≤ 2*A.δ := by
    have hy : (R.P.ref e.l e.r).gap M.ref 0 ≤ A.δ/2 :=
      A.initial_gap (R.P.valid R.init hb) (S.P.valid S.init hc) he
    have hz : U.gap (R.P.ref e.l e.r) 0 = 0 := R.P.actual_zero _ _
    linarith only [U.gap_triangle (R.P.ref e.l e.r) M.ref 0,hy,hz,R.small,A.δ_pos]
  have hm := M.common ((R.P.members (R.binary_errors s hb)).solves A.scale) h₀
  exact (U.y_le M.ref t).trans ((hm t (by rwa [uIcc_of_le R.P.origin])).2.trans M.δ_small)

lemma ref_radius (hc : R.P.tiny e) (ht : t ∈ A.I) :
    threshold A.b < ‖R.baseline e t‖ := (A.survives (R.P.valid R.init hc)).r _ ht

lemma close_chart (s : R.Stopped) (hb : R.P.tiny e) (hc : S.P.tiny e)
    (he : A.key (R.seed e) = A.key (S.seed e)) (ht : t ∈ R.P.J) :
    Secant.Close (S.baseline e t) (R.scaled e t) (A.b^20) (radius A.b) := by
  have hx := R.near_chart S s hb hc he ht
  have hy := inner_bound A.large (S.ref_radius hc (R.P.full ht)) hx
  have hp : 0 < ‖R.scaled e t‖ :=
    pos_of_mul_pos_left (by linarith only [hy] : 0 < ‖R.scaled e t‖*A.b^20) (pow_pos A.bp _).le
  exact ⟨hp,(inv_le_iff_one_le_mul₀ hp).mpr (by linarith only [hy]),hx⟩

lemma close_ref (hc : R.P.tiny e) (ht : t ∈ A.I) :
    Secant.Close (R.baseline e t) (R.baseline e t) (A.b^20) (radius A.b) := by
  have hx := R.ref_radius hc ht
  have hp := (div_pos (by norm_num : (0:ℝ)<2) (pow_pos A.bp 20)).trans hx
  refine ⟨hp,(inv_le_iff_one_le_mul₀ hp).mpr ?_,?_⟩
  · rw [threshold,div_lt_iff₀ (pow_pos A.bp _)] at hx
    linarith
  · rw [sub_self,norm_zero,Tube.radius]; exact (inv_pos.mpr (pow_pos A.bp _)).le

end
end NewtonI.Physical.Trial
