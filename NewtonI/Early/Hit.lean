import NewtonI.Early.Follow
import NewtonI.Early.Target

open Filter Set Function MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical Sym2
open CoulombR3.Section1
namespace NewtonI.Early
open Particles
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 90000
variable {N m q p M a b c K B d : ℝ}

open Binary Physical Passage
variable {A : Cover.Family} {R : Trial A} {bg : Background} {e : Edge A.n} {t s τ ε : ℝ}
  {n : ℕ} {D : Setup} {x y : Two} {I : NewtonBackground} {err : ℝ} {h : 0 < err}
open Descent

lemma input (R : Trial A) (e : Edge A.n) (hi : R.G.Q e < 1) (p : ℝ) :
    (model A.D p).input (R.G.Q e / A.S) A.M (seed R e) := by
  have sp := A.D.hs
  have eq : Pair.scale A.n * (R.G.Q e / A.S) = R.G.Q e := by
    rw [← A.scale, Cover.Family.S,mul_div_cancel₀ _ sp.ne']
  have sep := R.P.regular.apart _ R.P.zero e.l e.r e.ne
  rw [R.P.regular.initial] at sep
  exact (model A.D p).input_of_sample R.P.size A.scale (eq.trans_lt hi)
    (by rw [binary,eq]; exact (R.P.pulseQ e.ne).ge)
    (norm_sub_pos_iff.mp sep) (R.init.compact _) (R.init.compact _)

lemma input_large (hd : R.deep e) : 2 ≤ R.G.Q e / A.S := by
  rw [le_div_iff₀ A.D.hs]
  have z := mt (R.P.small e.ne).2 hd.1.2
  exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left A.large A.D.hs.le).trans
    (lt_of_not_ge z).le)

def boxSize (bg : Background) := 2*bg.M + bg.E
lemma boxSize_pos (bg : Background) : 0 < boxSize bg := by
  unfold boxSize; linarith [bg.hM,bg.hE]

lemma reach (s : R.Stopped) (hd : R.deep e) (hm : Matches bg A A.n)
    (c : R.q = qChoice bg err h) (pay : Paid bg err A.n)
    (slow : R.G.Q e ≤ R.N^(-(7:ℝ)/25)) (lo : q/2 ≤ R.G.Q e) (hi : R.G.Q e ≤ q)
    (eq : R.G.θ e = R.N^(df bg err)) (ep : p = distance R.N⁻¹ q (R.G.θ e))
    (ht : t ∈ R.traverse s hd) :
    (model A.D p).trace (seed R e) t ∈ window R.N⁻¹ p q (W bg.L0) (boxSize bg) := by
  have hq := (R.G.QQ e).trans_le hi
  have hon : R.G.Q e < 1 :=
    slow.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg R.G.N_one (by norm_num))
  have dp := zero_lt_one.trans_le hd.2
  have mp := inv_pos.mpr R.nn
  have hp : p ≤ R.G.p e := by
    rw [ep]
    exact (class_range mp (R.G.pp e) (R.G.QQ e) dp (R.G.θ_eq e) lo hi
      (half_le_self dp.le) le_rfl).1
  have top : R.G.p e ≤ 4*p := by
    rw [ep]
    exact distance_upper mp (R.G.pp e) (R.G.QQ e) dp (R.G.θ_eq e) lo hq
  let D := model A.D p
  let y := seed R e
  have tr := follow s hd hm c pay (by linarith only [lo,slow]) hq eq ep hp
  have tt := R.traverse_subset s hd ht
  have time : t ∈ Icc 0 (R.G.τ e) := ⟨tt.1,ht.2⟩
  have a : t ∈ Icc 0 D.B.T := R.P.full tt
  have ini := input R e hon p
  have cen := D.centre_bound ini.1 a
  have en := physical_energy D A.scale ini (input_large hd) a
    (fun u hu => (tr u (Icc_subset_Icc_right time.2 hu)).2)
    (show D.S*(R.G.Q e / A.S) ≤ q by
      change A.S*(_/A.S) ≤ _; rw [mul_div_cancel₀ _ A.D.hs.ne']; exact hi)
  have low : p ≤ gap (R.P.two e.l e.r t) := hp.trans (R.G.minimal _ _ tt)
  have up : gap (R.P.two e.l e.r t) ≤ 2*R.G.p e := R.traverse_radius s hd ht
  have close := abs_le.mp (gap_close (R.P.two e.l e.r t) (D.trace y t))
  have small : ‖shift (R.P.two e.l e.r t) (D.trace y t)‖ ≤ p/8 := (tr t time).1
  refine ⟨?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,boxSize,← hm.2.2.2.1,← hm.2.2.2.2.1]
    exact cen
  rw [relative_eq,inv_one,one_smul]
  refine ⟨show p/2 ≤ gap (D.trace y t) by linarith only [close,small,low],
    show gap (D.trace y t) ≤ 16*p by linarith only [close,small,up,top,norm_nonneg (shift (R.P.two e.l e.r t) (D.trace y t))],?_⟩
  rw [← hm.2.2.2.2.2.2]
  exact en
end
end NewtonI.Early
