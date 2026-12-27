import CoulombR3.Section3.MomentPairs
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


def regularAt (p : LocalTestParams) (e : LocalEdge P) (f : LocalEdge Q) :=
  cost 2 n (min P.t₁ Q.t₁) (Repeat.radius e) (Repeat.radius f) ≤ (n:ℝ)^(-(p.chi/5))

lemma same_edge (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
    {j : Sym2 (Fin n)} (ne : ¬ j.IsDiag) :
    (labels hn hc j).left = (labels hn hc' j).left ∧
    (labels hn hc j).right = (labels hn hc' j).right := by
  let a := labels hn hc j
  let b := labels hn hc' j
  rcases Sym2.eq_iff.mp ((labels_spec hn hc j ne).trans (labels_spec hn hc' j ne).symm)
    with h|⟨l,r⟩
  · exact h
  have lt : a.left < a.right := a.property.1
  unfold a at lt
  rw [l,r] at lt
  exact False.elim (b.property.1.not_gt lt)

def Ordinary (p₁ : LocalTestParams) (B : ExtendedBackground) (A : ℝ)
    (P Q : GroupSystem n) :=
  ∀ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
    (j : Sym2 (Fin n)), ¬ j.IsDiag →
    ∀ b : ℝ, b < 1/10 → Pins.weight B A (labels hn hc j) ≤ P.N^b →
      regularAt p₁ (labels hn hc j) (labels hn hc' j)

/-- In the ordinary case σ₀ uses the *first*, largest member of the ν-list. -/
theorem ordinary (B : ExtendedBackground) (p₁ : LocalTestParams)
    {β γ C A c : ℝ} (hb : 0 < β) (hbg : β < γ) (hg : γ < 1/20)
    (hC : 0 < C) (hc : 0 < c) (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ P Q : GroupSystem n, Prefix B p₁ β γ C A c P →
      Prefix B p₁ β γ C A c Q → Ordinary p₁ B A P Q := by
  obtain ⟨n₀,h⟩ := exceptional_edges B p₁ hb hbg hg hC hc (by norm_num : (0:ℝ) ≤ 2) ha
  filter_upwards [eventually_ge_atTop n₀] with n hn P Q hp hq n3 a b j ne x small w
  obtain ⟨l,r⟩ := same_edge n3 a b ne
  apply (h n hn P Q hp hq _ _ l r).2 (x/2) (by linarith)
  rw [show 2*(x/2)=x by ring]
  exact w

theorem removed (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    {p₁ : LocalTestParams} (ord : Ordinary p₁ B A P Q)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
    (j : Sym2 (Fin n)) (ne : ¬ j.IsDiag) {a b : ℝ} (hb : b < 1/10) :
    let e := labels hn hc j
    let f := labels hn hc' j
    (Pins.weight B A e ≤ P.N^(-a) → Pins.weight B A f ≤ Q.N^(-a) →
      charge e f (common P Q) ≤ 4*A*Real.log n*(n:ℝ)^(-a)) ∧
    (Pins.weight B A e ≤ P.N^b → Pins.weight B A f ≤ Q.N^b →
      charge e f (common P Q) ≤ 4*A*Real.log n*(n:ℝ)^b ∧ regularAt p₁ e f) ∧
    ((e.dStar B.Tbar).real univ ≤ P.N^(-p.a/2) → (f.dStar B.Tbar).real univ ≤ Q.N^(-p.a/2) →
      charge e f (common P Q) ≤ 4*(n:ℝ)^(-p.a/2)) :=
  ⟨pair_charge L R,fun x y => ⟨pair_charge L R x y,ord hn hc hc' j ne b hb x⟩,
    prescribed_charge L R⟩

end
end CoulombR3.Section3.PinMoment
