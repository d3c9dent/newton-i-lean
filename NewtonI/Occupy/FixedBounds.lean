import NewtonI.Occupy.FixedScale

/-! Uniform comparison of the physical and dyadic velocity scales. -/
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

structure Balanced (P : Trial A) (e : Physical.Edge A.n) (D q : ℝ) : Prop where
  positive : 0 < q
  lower : P.N^(-(1/3:ℝ)) ≤ D^2*q
  upper : q ≤ D^2*P.G.Q e
  reverse : P.G.Q e ≤ D^2*q

lemma angles (R : Scale bg P K μ D) (edge : TightEdge P e) (ht : t ∈ P.P.J) :
    P.G.Q e ≤ D * P.P.qAt e.l e.r t ∧ P.P.qAt e.l e.r t ≤ D * P.G.Q e := by
  obtain ⟨x,y⟩ := isolated_scale R.room.ready.stop edge.1 t ht
  have p : 0 < P.P.qAt e.l e.r t := (P.G.path e).qq ht
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right R.fixed.time p.le),
    y.trans (mul_le_mul_of_nonneg_right ?_ (P.G.QQ e).le)⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ A.D.B.hT]
    linarith only [x]
  have a : Real.sqrt (P.G.θ e) ≤ 1 := by simpa using Real.sqrt_le_sqrt edge.2.le
  have h : 0 ≤ const A := by
    have hh := A.field.nn
    have hm := A.mass
    unfold const
    apply mul_nonneg <;> linarith
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left a h]) R.fixed.coeff

lemma balance (R : Scale bg P K μ D) (sm : P.G.w e ≤ P.N^μ)
    (edge : TightEdge P e) (test : Test P e.l e.r K p q) :
    Balanced P e D q ∧ base μ P.N ≤ p*q := by
  obtain ⟨t,ht,_,v,h⟩ := test.time
  obtain ⟨x,y⟩ := angles R edge ht
  have l := R.fixed.test
  have d := R.fixed.pos
  have tq : 0 < P.P.qAt e.l e.r t := (P.G.path e).qq ht
  have u := R.room.kinetic sm edge ht
  refine ⟨⟨test.speed,test.above.trans (mul_le_mul_of_nonneg_right
    (l.trans (le_self_pow₀ R.fixed.one (by decide))) test.speed.le),?_,?_⟩,
    (R.room.aligned R.fit sm edge test).2⟩
  · rw [sq,mul_assoc]
    exact v.trans (mul_le_mul l y tq.le d.le)
  rw [sq,mul_assoc]
  exact x.trans (mul_le_mul_of_nonneg_left (u.trans (h.trans
    (mul_le_mul_of_nonneg_right l test.speed.le))) d.le)

lemma balance_hinge (R : Scale bg P K μ D) (lo : P.G.Q e ≤ Q) (hi : Q ≤ 2*P.G.Q e) :
    Balanced P e D Q := by
  have u := (P.G.QQ _).trans_le lo
  have b : 2 ≤ D^2 := R.fixed.two.trans (le_self_pow₀ R.fixed.one (by decide))
  have a := le_mul_of_one_le_left u.le (one_le_two.trans b)
  exact ⟨u,((P.G.Q_lower e).trans lo).trans a,
    hi.trans (mul_le_mul_of_nonneg_right b (P.G.QQ e).le),lo.trans a⟩

def cost (D : ℝ) := 16*D^5
lemma cost_bound (d : 1 ≤ D) {m : ℕ} (h : m ≤ 5) :
    16*D^m ≤ cost D :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d h) (by norm_num)

lemma fast (R : Scale bg P K μ D) (field : Field bg P μ S o)
    (x : i ∈ S) (a : j ∈ S) (w : key e = s(i,j)) (m : some e ≠ o)
    (t : Test P i j K p q) (v : o = some g) (uq : Q ≤ 2*P.G.Q g)
    (l : Fast P e g) : paysFast (cost D) μ P.N Q p q := by
  have fo := touch w x a
  have z := field.isolate fo m (fun g' e' _ => Or.inr
    (by rw [←Option.some.inj (v.symm.trans e')];exact l))
  obtain ⟨r,pay⟩ := balance R (field.edge e (.inl fo.1) m) z (t.label w)
  have top := mul_le_mul_of_nonneg_right (cost_bound R.fixed.one (m:=2) (by decide)) t.speed.le
  unfold Fast at l
  exact ⟨pay,by linarith only [uq,l,r.reverse,top]⟩

end
end NewtonI.TwoChords.Residence.Fixed
