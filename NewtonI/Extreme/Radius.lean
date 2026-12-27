import NewtonI.Extreme.Tail

open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal Sym2
namespace NewtonI.Extreme
open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open NewtonI.Particles Physical Physical.Trial VP VP.Picard
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 8192
open scoped NewtonI.Descent
open NewtonI.Coordinates Physical.PinLedger Physical.SyncPin
open NewtonI.Tree
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size
variable {A : Cover.Family} {P Q : Trial A} {bg : Physical.Background}
  {err C₀ a C D G c B T b κ : ℝ} {h₀ : 0 < err} {ch : FixedChoice bg err h₀}
  {n k Mp g : ℕ} {I : Initial} {ht : 0 < T} {hT : T ≤ I.T₀}

open CoulombR3.Section3.Stop (Decay)
open SimpleGraph
open Physical.Prefix
open NewtonI.Descent (Band bands depth speed Class price tile wheels tick)
open NewtonI.Run (Draw)
variable {r z Qm ρ ξ : ℝ} {e : Physical.Edge A.n}
set_option linter.unusedSectionVars false
variable {i j : Fin A.n} {t u L M N ε γ δ η κ : ℝ}




open NewtonI.Descent (visit_outer visited union_price deep_cost banded)
variable {F : NewtonBackground} {v : Band}

lemma impact_eq (P : Trial A) (e : Physical.Edge A.n) :
    impact P e = P.N⁻¹*(P.G.p e)⁻¹ := by
  have u := P.G.QQ e
  rw [impact,Local.Edges.θ,mul_inv,mul_inv,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

lemma impact_mono (P : Trial A) (e : Physical.Edge A.n) (ht : t ∈ P.P.J) :
    (P.N * P.P.r e.l e.r t)⁻¹ ≤ impact P e := by
  rw [impact_eq,mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (P.P.rr e.ne ht) (P.G.pp e)).mpr (P.G.minimal e _ ht)) (inv_pos.mpr P.nn).le

lemma binary_small (u : Stop.Usable P ch C₀ C) (t : P.P.tiny e) : impact P e ≤ 1 := by
  have h : A.S ≤ P.G.p e*A.b^20 := (u.sep e t _ (P.G.nearest e)).le
  have b : A.b^20 ≤ A.S*P.N := by
    rw [P.scale,Cover.Family.S,A.scale,u.choice]
    change (P.N ^ kappa bg err)^20 ≤ P.N^(-(1:ℝ)/3)*P.N
    rw [← Real.rpow_mul_natCast P.nn.le,← Real.rpow_add_one P.nn.ne']
    refine Real.rpow_le_rpow_of_exponent_le P.one ?_
    push_cast
    linarith only [kappa_cf bg h₀,cf_tenth bg h₀]
  have s : 0 < A.S := by
    rw [Cover.Family.S,A.scale,Pair.scale]
    exact Real.rpow_pos_of_pos P.nn _
  have p := P.G.pp e
  rw [impact_eq,← mul_inv]
  apply inv_le_one_of_one_le₀
  apply le_of_mul_le_mul_left _ s
  rw [mul_one]
  exact h.trans ((mul_le_mul_of_nonneg_left b p.le).trans_eq (by ring))

lemma fast (u : Stop.Usable P ch C₀ C) (a : P.traceSize) (h : 1 < impact P e) :
    P.passing e ∧ P.N^(-P.q.c) ≤ P.G.Q e := by
  have pass : P.passing e := by
    refine ⟨?_,fun t => h.not_ge (binary_small u t)⟩
    by_contra v
    have q : (P.G.p e)⁻¹ ≤ P.N :=
      (P.weak_inverse u.stop a v (P.G.nearest e)).trans
        (Real.rpow_le_self_of_one_le P.one (by have t := P.L.hlam_lt;norm_num at t;linarith only [t]))
    rw [impact_eq] at h
    exact h.not_ge ((mul_le_mul_of_nonneg_left q (inv_pos.mpr P.nn).le).trans_eq
      (inv_mul_cancel₀ P.nn.ne'))
  refine ⟨pass,le_of_not_gt fun l => h.not_ge ?_⟩
  have m := mul_le_mul (P.penetration u.stop pass) (pow_le_pow_left₀ (P.G.QQ e).le l.le 2)
    (sq_nonneg _) (Real.rpow_nonneg P.nn.le _)
  refine m.trans ?_
  rw [← Real.rpow_mul_natCast P.nn.le,← Real.rpow_add P.nn]
  apply Real.rpow_le_one_of_one_le_of_nonpos P.one
  push_cast
  linarith only [P.q.shallow,P.q.hc,P.q.hk]

lemma expensive (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (u : Stop.Usable P ch C₀ C) (h : C₀ < impact P e) : 0 < P.penalty C₀ e := by
  obtain ⟨hp,q⟩ := fast u (u.word u.toPrefixOK s m).tl
    (lt_trans (by linarith only [s.cutoff]) h)
  have d : P.G.Q e ≤ 1 := (P.arc_Q u.stop hp) ▸ (P.arc u.stop hp).Q_one
  have x := mul_le_of_le_one_right (P.G.θ_pos e).le (pow_le_one₀ (P.G.QQ e).le d (n:=2))
  rw [penalty,ite_eq_left q]
  exact lt_max_of_lt_right (Real.log_pos ((one_lt_div (by linarith only [s.cutoff])).mpr (h.trans_le x)))

lemma aggregate_impact (s : Tuned bg ch Mp C₀ A.n) (m : Matches bg A A.n)
    (u : Stop.Usable P ch C₀ C) (e : Physical.Edge A.n) :
    impact P e ≤ C₀ * P.N^(dg bg err) := by
  have c : 1 ≤ C₀ := by linarith only [s.cutoff]
  rcases le_or_gt (impact P e) 1 with a|h
  · exact a.trans (one_le_mul_of_one_le_of_one_le c (Real.one_le_rpow P.one (dg_pos bg h₀).le))
  obtain ⟨hp,q⟩ := fast u (u.word u.toPrefixOK s m).tl h
  have d : P.G.Q e ≤ 1 := (P.arc_Q u.stop hp) ▸ (P.arc u.stop hp).Q_one
  have p := (Finset.single_le_sum (f:=P.penalty C₀) (fun i _ => P.penalty_nn _ i)
    (Finset.mem_univ e)).trans u.aggregate
  refine (mul_le_of_le_one_right (P.G.θ_pos e).le (pow_le_one₀ (P.G.QQ e).le d (n:=2))).trans
    ((P.angle_price s.cutoff q).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans c)))
  rwa [Real.rpow_def_of_pos P.nn,Real.exp_le_exp,mul_comm (Real.log P.N)]


end
end NewtonI.Extreme

