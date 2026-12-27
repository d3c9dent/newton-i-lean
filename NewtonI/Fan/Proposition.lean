import NewtonI.Fan.Replace

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Fan
noncomputable section
set_option maxHeartbeats 950000

open CoulombR3.Section2 Pair Weights Particles Physical Physical.Prefix Occupation Net
open scoped Classical
set_option maxRecDepth 3800
variable {A : Cover.Family} {B : NewtonExtended} {q : Settings} {n : ℕ} {t u p d U C D G L r b s : ℝ}

open Physical.Trial
universe v
variable {M E H : ℝ} {Ω : Type v} [MeasurableSpace Ω]

def Works (A : Cover.Family) (S : NewtonSample B.toNewtonBackground A.n Ω)
    (q : Settings) (K : ℕ) (ω : Ω) : Prop :=
  ∀ R : Trial A, R.q = q → (∀ i, R.P.x i = S.Z i ω) → R.Stopped →
    FanExtendedTree R.w R.ws (R.N^(2:ℝ)) → Bound R.w K

lemma resolves_eventual (L : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, resolves n (shiftCost L C) := by
  obtain ⟨n₀,_,h⟩ := eventually_fan_hit_small (2*(shiftCost L C+1))
    (mul_nonneg (by norm_num) (add_nonneg (shift_nn hc _) zero_le_one))
  exact tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop n₀).mono h)

lemma apply_table (hB : A.D.B = B.toNewtonBackground)
    (h : Uniform (bulkK0 beta0) B.L0 A.M B.Emax C)
    (a : Point.Ready A beta0) (hl : q.test.lamStar ≤ beta0)
    (ht : TraceSize q A.H A.M B.Emax A.n) (hr : Room q.K A.M B.Emax A.n)
    (hs : resolves A.n (shiftCost B.L0 C)) (he : Expected.{v} B A.n)
    (S : NewtonSample B.toNewtonBackground A.n Ω) :
    High S.P ((A.n:ℝ)^(-(2:ℝ))) (Works A S q (fanM0_80 (C₄ C))) := by
  have hL : A.D.B.L0 = B.L0 := by rw [hB]
  have hE : A.D.B.Emax = B.Emax := by rw [hB]
  obtain ⟨F,hF,hf⟩ := directory hB h a hL rfl hE
  have hc : (Fintype.card F:ℝ) ≤ (A.n:ℝ)^(C₄ C:ℝ) := by simpa using hF
  apply (counting a.one he S (fun i : F => i.1) hc).mono
  intro ω hw R eq hx s tree m i j walk hwalk
  subst q
  rw [← hE] at ht hr
  obtain ⟨e,he',hfit⟩ := hf ⟨R,i,j⟩ s ht (R.fan_tree tree) hl hr
  exact Fan.bound hfit hB s ht hx h.large hs tree (hw ⟨e,he'⟩) hwalk

/-- p:fan, including cycles. The bound is fixed at the coarse scale.
The trace and coarse room conditions are all eventual, before choosing
the full history, either endpoint or the family of paths. -/
theorem proposition_fan (B : NewtonExtended) (M : ℝ) (hm : 1 ≤ M) :
    ∃ M₀ : ℕ, ∀ (H : ℝ) (q : Settings) (p : ℕ), 0 < p →
    (∃ p', q.Fits p' p) → q.test.lamStar < beta0/10 → q.κ*(p:ℝ) ≤ beta0 →
    ∀ᶠ n : ℕ in atTop, ∀ A : Cover.Family, A.n = n → A.D.B = B.toNewtonBackground →
      A.M = M → A.H = H → A.p = p → A.b = q.b n →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (S : NewtonSample B.toNewtonBackground A.n Ω),
        High S.P ((n:ℝ)^(-(2:ℝ))) (Works A S q M₀) := by
  obtain ⟨C,h⟩ := Net.uniform (bulkK0 beta0) B.L0 M B.Emax B.hL0
    (zero_lt_one.trans_le hm) B.hEmax
  refine ⟨fanM0_80 (C₄ C),?_⟩
  rintro H q p hp ⟨p',hf⟩ hl hk
  filter_upwards [Point.size_eventual q hp bpos hk (bsmall.trans (by norm_num)) H M,
    trace_eventual q H M B.Emax hf,room_eventual q.K M B.Emax,
    resolves_eventual B.L0 h.large,expected_eventual.{v} B] with n a ht hr hs he
  intro A hn hB hM hH hP hb Ω _ S
  subst n M H p
  rw [← hb] at a
  exact apply_table hB h a (by linarith [bpos]) ht hr hs he S

end
end NewtonI.Fan
