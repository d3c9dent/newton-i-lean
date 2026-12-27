import CoulombR3.Section3.MomentForest
open SimpleGraph MeasureTheory Set Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.PinMoment
open Section1 Section2 Section2.Repeat Section2.Sync Pins
noncomputable section
set_option maxHeartbeats 2200000
variable {n : ℕ} {P Q : GroupSystem n} {e : LocalEdge P} {f : LocalEdge Q}
  {B : ExtendedBackground} {u : Calibration} {p : LocalTestParams} {A d M : ℝ}


open Powers
variable {α β γ C c : ℝ} {p₁ : LocalTestParams} {g k i : ℕ}
attribute [local irreducible] wide levels fine size

def Stage (B : ExtendedBackground) (u : Calibration) (ha : 0 < α) (p₁ : LocalTestParams)
    (g k i : ℕ) (A d M : ℝ) (n : ℕ) :=
  let ν := levels g α p₁.nu
  let p := param ha p₁ g i
  ∀ {P Q : GroupSystem n} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
      (h : 3 ≤ (n:ℝ)) (L : ℝ) (b : ℕ) (H : Full n) (r : Request n) (t : Times n),
    r.slot = i →
    ∀ {D d₀ : ℕ → ℝ},
    Listed B u p₁ ha g A D d₀ P → Listed B u p₁ ha g A D d₀ Q →
    Ordinary p₁ B A P Q →
    let base := param ha p₁ g (g+1)
    Timetable P B u base A d M → Timetable Q B u base A d M →
    Valid B u base A (labels hn hc) H g k b ν r →
    Valid B u base A (labels hn hc') H g k b ν r →
    t ∈ eligible B u base A d M (labels hn hc) H h L g k b ν r →
    t ∈ eligible B u base A d M (labels hn hc') H h L g k b ν r →
    ∀ j < count g, Estimates B u p₁ p A M (ν (i+1))
      (fine g α (ν i) j) (wide g α (ν i) j) H hn hc hc' k r.sync t

theorem stage (B : ExtendedBackground) (u : Calibration) (ha : 0 < α) (p₁ : LocalTestParams)
    (g k i : ℕ) (hi : i ≤ g) (hA : 0 < A) (hm : 1 ≤ M)
    (s : Slots g (levels g α p₁.nu) d) :
    ∀ᶠ n : ℕ in atTop, Stage B u ha p₁ g k i A d M n := by
  let ν := levels g α p₁.nu
  let p := param ha p₁ g i
  let base := param ha p₁ g (g+1)
  let J := Powers.list ha p₁.hnu_pos (levels_pos ha p₁.hnu_pos g (g+1)) le_rfl i hi
  have small : d < p.nu / 100000 := s.2.1.trans_le
    (div_le_div_of_nonneg_right (s.le (show i ≤ g+1 by omega) le_rfl) (by norm_num))
  have hd : d < ν (i+1) := s.d_lt (by omega)
  obtain ⟨K,hk,al⟩ := align B u p hA
  have atJ (j : Fin (count g)) := sync_budget u p k hk hA J.hν_pos hd
      (stage_gaps J j).1 (stage_gaps J j).2
  have sync := (Filter.eventually_all_finite (Set.finite_univ (α:=Fin (count g)))).mpr
    (fun j _ => atJ j)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (budget u hA hm s.1 p small),al,
    tendsto_natCast_atTop_atTop.eventually sync] with n big aln sj
  intro P Q hn hc hc' h L b H r t slot D d₀ pl ql ord _ pt qt pv qv pe qe j hj
  obtain ⟨x,y,z⟩ := pl i (by omega)
  obtain ⟨x',y',z'⟩ := ql i (by omega)
  let l : Lane P B u p A d M :=
    ⟨base,rfl,pt,by rw [pt.size]; exact big,D i,d₀ i,x,y,z⟩
  let m : Lane Q B u p A d M :=
    ⟨base,rfl,qt,by rw [qt.size]; exact big,D i,d₀ i,x',y',z'⟩
  have eq : p.nu = ν r.slot := by rw [slot]; rfl
  have left := reading l pv eq pe
  have right := reading m qv eq qe
  have bd : J.b ⟨j,hj⟩ < 1/10 := by
    have z₀ : J.b ⟨j,hj⟩ < p.chi/10000 := J.b_lt_chi_div _
    have zu := p.chi_le_ten_neg4
    norm_num at zu
    linarith only [zu,z₀]
  refine estimates l m hm (aln l) (aln m) (sj ⟨j,hj⟩ trivial) J.hν_lt.le ord bd left right ?_ ?_
  · intro e he hs
    have hg := pv.2.1 e he
    rw [slot] at hg
    exact hg.resolve_left hs.not_ge
  · intro e he hs
    have hg := qv.2.1 e he
    rw [slot] at hg
    exact hg.resolve_left hs.not_ge

end
end CoulombR3.Section3.PinMoment
