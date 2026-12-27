import CoulombR3.Section3.MomentSmall
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


def touching (j : Sym2 (Fin n)) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun k =>
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ j = s(a,b) ∧ k = s(b,c) ∧ k ≠ j

lemma local_amount (e : LocalEdge P) (E : Set ℝ) :
    e.localD E = amount e (E ∩ Icc 0 P.t₁) := by
  simp only [LocalEdge.localD,GroupSystem.D_int,amount,cubic,Repeat.radius,mul_inv,integral_const_mul]

lemma label_sum (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (j : Sym2 (Fin n))
    (g : LocalEdge P → ℝ) (nn : ∀ i, 0 ≤ g i) :
    ∑ k ∈ touching j, g (labels hn hc k) ≤ ∑ i ∈ (labels hn hc j).neighbors, g i := by
  have good (k) (h : k ∈ touching j) :
      ¬ k.IsDiag ∧ (labels hn hc j).Adj (labels hn hc k) := by
    obtain ⟨a,b,c,r,s,rfl,rfl,t⟩ := (Finset.mem_filter.mp h).2
    exact ⟨by simpa using s,Reduction.Blocks.shared hn hc r s t⟩
  have inj : InjOn (labels hn hc) (touching j) := by
    intro i hi k hk eq
    rw [← labels_spec hn hc i (good i hi).1,← labels_spec hn hc k (good k hk).1,eq]
  rw [← Finset.sum_image inj]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => nn i)
  intro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(good k hk).2⟩

theorem Lane.adjacent (L : Lane P B u p A d M) {x s : ℝ}
    (hx : L.Allowed e x) (h : matched B u p e) (sc : fast p e) (hs : s ≤ P.t₁) :
    ∑ g ∈ e.neighbors, amount g (window p (n:ℝ) s (pin x)) ≤ (n:ℝ)^(-10*p.chi) := by
  rw [← L.table.size]
  obtain ⟨F,_,near,_,z⟩ := L.angle hx h sc
  refine le_trans ?_ z
  apply Finset.sum_le_sum
  intro g _
  rw [local_amount]
  refine amount_mono L.table.h0 ?_ inter_subset_right
  intro t ht
  have d : 0 ≤ t ∧ t ≤ P.t₁ := ⟨ht.1.1,ht.1.2.trans hs⟩
  refine ⟨⟨?_,?_,?_⟩,d⟩
  · change |t-F.tau| ≤ hν p P.N / 4
    have v : |t-pin x| ≤ hν p P.N/8 := ht.2
    linarith [abs_sub_le t (pin x) F.tau,abs_nonneg (pin x - F.tau)]
  · linarith [d.1,B.hTbar]
  · exact d.2.trans L.table.maxTime

theorem adjacent_both (L : Lane P B u p A d M) (R : Lane Q B u p A d M)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0) (j : Sym2 (Fin n))
    {x : ℝ} (a : L.Allowed (labels hn hc j) x) (b : R.Allowed (labels hn hc' j) x)
    (h : matched B u p (labels hn hc j)) (h' : matched B u p (labels hn hc' j))
    (l : fast p (labels hn hc j)) (r : fast p (labels hn hc' j)) :
    let W := window p n (min P.t₁ Q.t₁) (pin x)
    ∑ i ∈ touching j, charge (labels hn hc i) (labels hn hc' i) W ≤ 4*(n:ℝ)^(-10*p.chi) := by
  intro W
  have c : Copies P Q := ⟨L.table.h0,R.table.h0,L.table.size,R.table.size⟩
  have mw : MeasurableSet W := window_meas .. 
  have sub : W ⊆ common P Q := inter_subset_left
  have x₁ := (label_sum hn hc j (fun e => amount e W) (fun _ =>
    setIntegral_nonneg mw fun _ ht => cubic_nonneg L.table.h0 (left (sub ht)))).trans
    (L.adjacent a h l (min_le_left _ Q.t₁))
  have x₂ := (label_sum hn hc' j (fun e => amount e W) (fun _ =>
    setIntegral_nonneg mw fun _ ht => cubic_nonneg R.table.h0 (right (sub ht)))).trans
    (R.adjacent b h' r (min_le_right P.t₁ _))
  refine le_trans (Finset.sum_le_sum fun i _ => c.charge_le (labels hn hc i) (labels hn hc' i)
    mw sub) ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith

end
end CoulombR3.Section3.PinMoment
