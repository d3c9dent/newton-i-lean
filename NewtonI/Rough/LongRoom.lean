import NewtonI.Rough.LongPrice

open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal NNReal Interval Topology Sym2 RealInnerProductSpace Classical
open CoulombR3.Section1 CoulombR3.Section2
namespace NewtonI.Rough
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 90000

variable {N x a b c d y z w p q k T R K P C D : ℝ} {i j l : ℕ}
variable {B : RoughSpatialField}

lemma Room.bad (L : Room N x B a b) (h0 : 0 ∈ Icc a b) (hR : 0 < R) (r : R ≤ x)
    {H : ℝ} (hh : 0 < H) (hc : H ≤ x) :
    (badCost a b R H * ENNReal.ofReal (b-a)).toReal ≤ x^30 := by
  have l := L.toLarge
  have hb := sub_nonneg.mpr (h0.1.trans h0.2)
  have f := l.unit hb L.span
  have A := (l.fixed (a:=257) (by norm_num) (by norm_num)).mul (l.unit unitBallVolumeR3_nonneg L.ball)
  have V := A.mul ((l.unit hR.le r).pow 2)
  have J := ((l.unit hh.le hc).mul V).mul V
  have G := (J.add (((f.mul A).mul V).add ((f.mul V).mul A))).mul f
  unfold badCost
  dsimp only
  rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal V.nonneg, ENNReal.toReal_ofReal A.nonneg,
    ENNReal.toReal_ofReal hh.le]
  exact (G.up (by decide : (1+4+4)+(1+2+4+(1+4+2)+1)+1+1 ≤ 30)).bound

lemma Room.phase (L : Room N x B a b) (h0 : 0 ∈ Icc a b) (hR : 0 < R) (r : R ≤ x) :
    let c := Real.exp (max 1 B.lip * (b-a))
    let l := B.remainder * (b-a) * Real.exp (3 * max 1 B.lip * (b-a)) * (c^2+c)
    (12*R*(1+l)+1)^3 ≤ x^30 := by
  intro c l
  have q : 0 ≤ l := by
    have := B.remainder_nonneg
    have := sub_nonneg.mpr (h0.1.trans h0.2)
    unfold l c; positivity
  have f := L.toLarge
  have i := f.fixed (a:=1) (by norm_num) (by norm_num)
  have p := ((f.fixed (a:=12) (by norm_num) (by norm_num)).mul
    (f.unit hR.le r)).mul (i.add (f.unit q L.curvature))
  exact (((p.add i).pow 3).up (by decide : (2+3+1+1)*3 ≤ 30)).bound

lemma Room.hit (L : Room N x B a b) (h0 : 0 ∈ Icc a b) (ht : 0 ≤ T) (htb : T ≤ b)
    (hc : 0 < C) (c : C ≤ x) :
    (T+C)*(1+2*C)^3*C^3*unitBallVolumeR3^2*C^2 ≤ x^30 := by
  have f := L.toLarge
  have i := f.fixed (a:=1) (by norm_num) (by norm_num)
  have j := f.fixed (a:=2) (by norm_num) (by norm_num)
  have t := f.unit ht (show T ≤ x by linarith only [L.span,h0.1,htb])
  have w := f.unit hc.le c
  have v := f.unit unitBallVolumeR3_nonneg L.ball
  have g := (t.add w).mul ((i.add (j.mul w)).pow 3)
  exact (((((g.mul (w.pow 3)).mul (v.pow 2)).mul (w.pow 2))).up
    (by decide : 3+4*3+3+2+2 ≤ 30)).bound

lemma Room.duration (L : Room N x B a b) (h0 : 0 ∈ Icc a b) :
    (ENNReal.ofReal (b-a)^2).toReal ≤ x^30 := by
  have p := L.toLarge.unit (sub_nonneg.mpr (h0.1.trans h0.2)) L.span
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal p.nonneg]
  exact ((p.pow 2).up (by decide : 1*2 ≤ 30)).bound

end
end NewtonI.Rough

