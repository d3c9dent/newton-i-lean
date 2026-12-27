import NewtonI.Occupy.FixedBounds

/-! Comparison paths within K times the prescribed error have a uniform
occupation bound at every radius above the prescribed scale. -/
open Set MeasureTheory Function Filter
open scoped Classical Topology ENNReal Sym2
namespace NewtonI.TwoChords.Residence.Fixed
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Physical NewtonI.Physical.Trial NewtonI.Timing
open NewtonI.Spread (Short)
open NewtonI.Anchor (wallet mu₀ mu_gap iota)
open NewtonI.Seed (mu₁)
open CoulombR3.Section3.TwoChords.Residence (base thick thin)
open CoulombR3.Section3.Coordinates.Replay

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 88000
set_option maxRecDepth 4500

variable {B : Coarse.Kit} {bg : Physical.Background}
    {A : Cover.Family} {P : Trial A} {e f g : Physical.Edge A.n} {i j z : Fin A.n}
    {s t p q Q D K C b δ μ err : ℝ} {X Y : ℝ → PhasePoint}
    {S : Set (Fin A.n)} {o : Option (Physical.Edge A.n)}

structure Close (B : Coarse.Kit) (P : Trial A) (K μ : ℝ)
    (i : Fin A.n) (X : ℝ → PhasePoint) : Prop where
  cont : ContinuousOn X B.interval
  near : Residence.near B P i X (K * thick μ P.N)

lemma compare [Short B] (R : Scale bg P K μ D)
    (nb : ¬P.P.tiny e) (pq : 0 < q) (lo : ∀ t ∈ P.P.J, q ≤ P.P.qAt e.l e.r t)
    (x : Close B P K μ e.l X) (y : Close B P K μ e.r Y)
    (hs : s ≤ P.P.s) (hb : 0 < b) (hd : 0 < δ) (hδ : thick μ P.N ≤ δ) :
    peak (untilTime B s) b δ X Y ≤ ENNReal.ofReal (factor P.Cdist * K / (b*q)) := by
  have eq : factor P.Cdist*K/(b*q) = 4*((20+2*P.Cdist)*(3*K)/q)/b := by
    unfold factor
    ring
  have pc := P.dist_pos
  have pk := zero_lt_one.trans_le R.fixed.positive
  rw [eq]
  refine kernel hb (by positivity) hd (isClosed_Icc.inter isClosed_Iic)
    (x.cont.mono inter_subset_left) (y.cont.mono inter_subset_left) ?_
  intro p pd
  have hp := hd.trans_le pd
  refine (measure_mono ?_).trans ((residence B R.room.ready.stop R.room.light nb pq lo
    (genuine nb) (3*K*p) (by positivity)).trans_eq (by congr 1;ring))
  rintro t ⟨⟨ht,ht'⟩,m⟩
  have a : t ∈ Icc (-B.Tbar) P.P.s := ⟨ht.1,(mem_Iic.mp ht').trans hs⟩
  have c := mul_le_mul_of_nonneg_left (hδ.trans pd) pk.le
  exact ⟨a,(x.near.pair y.near a).1.trans (by
    linarith only [m,c,le_mul_of_one_le_left hp.le R.fixed.positive])⟩

lemma tight [Short B] (R : Scale bg P K μ D) (w : key e = s(i,j))
    (x : Close B P K μ i X) (y : Close B P K μ j Y)
    (hs : s ≤ P.P.s) (nb : ¬P.P.tiny e)
    (pq : 0 < q) (lo : ∀ t ∈ P.P.J, q ≤ P.P.qAt e.l e.r t)
    (cap : D^2 ≤ C*q) :
    Tight B X Y s (thick μ P.N) (thin μ P.N) C := by
  intro δ hd hδ
  have hb : 0 < thin μ P.N := Real.rpow_pos_of_pos P.nn _
  have top : factor P.Cdist * K ≤ D^2 := by
    rw [sq]
    exact mul_le_mul R.fixed.kernel R.fixed.test (zero_le_one.trans R.fixed.positive) R.fixed.pos.le
  have fee : factor P.Cdist*K / (thin μ P.N*q) ≤ C / thin μ P.N := by
    rw [div_le_div_iff₀ (by positivity) hb,mul_comm (thin μ P.N),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (top.trans cap) hb.le
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal fee)
  rcases ends w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact compare R nb pq lo x y hs hb hd hδ
  rw [peak,BTest_comm]
  exact compare R nb pq lo y x hs hb hd hδ

lemma speed_transfer (x : Close B P K μ i X) (y : Close B P K μ j Y)
    (ht : t ∈ Icc (-B.Tbar) P.P.s) :
    ‖(X t).2-(Y t).2‖ ≤ ‖P.P.v i j (max t 0)‖ + 2*(K*thick μ P.N) :=
  (x.near.pair y.near ht).2

lemma strong [Short B] (R : Scale bg P K μ D) (w : key e = s(i,j))
    (edge : TightEdge P e) (x : Close B P K μ i X) (y : Close B P K μ j Y)
    (hs : s ≤ P.P.s) (u : Balanced P e D q) :
    Strong B P μ (cost D) X Y s q := by
  have d := R.fixed.pos
  have pq := u.positive
  have de : 0 ≤ thick μ P.N := Real.rpow_nonneg P.nn.le _
  constructor
  · intro t ht
    have h : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le ht.2 P.P.origin⟩
    have v := isolated_speed R.room.ready.stop edge.1 h edge.2.le
    rw [←(transport P w (max t 0)).2.1] at v
    have c := mul_le_mul R.fixed.coeff u.reverse (P.G.QQ e).le d.le
    have l := mul_le_mul R.fixed.test (R.room.small_error.trans u.lower) de d.le
    refine (speed_transfer x y ht).trans ?_
    have z := mul_le_mul_of_nonneg_right (cost_bound R.fixed.one (m:=3) (by decide)) pq.le
    linarith only [v,c,l,z,mul_pos (pow_pos d 3) pq]
  refine tight (C:=cost D/q) R w x y hs edge.1.2 (div_pos pq (pow_pos d 3)) ?_ ?_
  · intro t ht
    apply (div_le_iff₀' (pow_pos d 3)).mpr
    rw [pow_succ D 2,mul_assoc]
    exact u.upper.trans (mul_le_mul_of_nonneg_left (angles R edge ht).1 (sq_nonneg _))
  rw [div_mul_div_cancel₀ pq.ne']
  apply (le_div_iff₀ (pow_pos d 3)).mpr
  rw [← pow_add]
  exact le_mul_of_one_le_left (pow_pos d 5).le (by norm_num : (1:ℝ) ≤ 16)

lemma crude [Short B] (R : Scale bg P K μ D) (field : Field bg P μ S o)
    (a : i ∈ S) (b : j ∈ S) (xn : i ≠ j)
    (x : Close B P K μ i X) (y : Close B P K μ j Y) (hs : s ≤ P.P.s) :
    Speed B P X Y (cost D) 1 ∧
    Tight B X Y s (thick μ P.N) (thin μ P.N) (cost D * P.N^(1/3:ℝ)) := by
  have w := key_make xn
  have nb := field.no_binary (e:=Edge.make xn) (.inl (touch w a b).1)
  constructor
  · intro t ht
    have h : max t 0 ∈ P.P.J := ⟨le_max_right ..,max_le ht.2 P.P.origin⟩
    have de : 0 ≤ thick μ P.N := Real.rpow_nonneg P.nn.le _
    have m : thick μ P.N ≤ 1 := R.room.small_error.trans
      (Real.rpow_le_one_of_one_le_of_nonpos P.one (by norm_num))
    have l := mul_le_mul R.fixed.test m de R.fixed.pos.le
    have z := cost_bound R.fixed.one (m:=1) (by decide)
    rw [pow_one] at z
    exact (speed_transfer x y ht).trans (by
      linarith only [R.fixed.speed,field.velocity a b h,l,z,R.fixed.pos])
  refine tight (C:=cost D * P.N^(1/3:ℝ)) (e:=Edge.make xn) R w x y hs nb
    (Real.rpow_pos_of_pos P.nn (-(1/3:ℝ)))
    (fun t h => by rw [←neg_div]; exact (P.G.path (Edge.make xn)).scale_lower t h) ?_
  rw [mul_assoc,←Real.rpow_add P.nn,add_neg_cancel,Real.rpow_zero,mul_one]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 16)).trans
    (cost_bound R.fixed.one (by decide))

end
end NewtonI.TwoChords.Residence.Fixed
