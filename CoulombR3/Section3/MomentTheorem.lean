import CoulombR3.Section3.MomentStage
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

def PrefixList (B : ExtendedBackground) (p₁ : LocalTestParams) (ha : 0 < α) (g : ℕ)
    (β γ C A c : ℝ) (P : GroupSystem n) :=
  ∀ i ≤ g+1, Prefix B (param ha p₁ g i) β γ C A c P

def BothTimes (B : ExtendedBackground) (u : Calibration) (p₁ : LocalTestParams)
    (ha : 0 < α) (g k : ℕ) (A d M : ℝ) (P Q : GroupSystem n) :=
  let ν := levels g α p₁.nu
  let base := param ha p₁ g (g+1)
  ∀ (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
      (h : 3 ≤ (n:ℝ)) (L : ℝ) (b : ℕ) (H : Full n) (r : Request n) (t : Times n),
    Valid B u base A (labels hn hc) H g k b ν r →
    Valid B u base A (labels hn hc') H g k b ν r →
    t ∈ eligible B u base A d M (labels hn hc) H h L g k b ν r →
    t ∈ eligible B u base A d M (labels hn hc') H h L g k b ν r →
    ∀ j < count g, Estimates B u p₁ (param ha p₁ g r.slot) A M (ν (r.slot+1))
      (fine g α (ν r.slot) j) (wide g α (ν r.slot) j) H hn hc hc' k r.sync t

/-- Direct application with the common calibration and C₁₁ of Lemma 3.4. -/
theorem from_goodtimes (ha : 0 < α) (p₁ : LocalTestParams) (g k : ℕ)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 1/20)
    (hC : 0 < C) (hA : 0 < A) (hc : 0 < c)
    (avail : u.available B β) (hm : 1 ≤ M) (s : Slots g (levels g α p₁.nu) d) :
    ∀ᶠ n : ℕ in atTop, ∀ P Q : GroupSystem n,
      PrefixList B p₁ ha g β γ C A c P → PrefixList B p₁ ha g β γ C A c Q →
      Timetable P B u (param ha p₁ g (g+1)) A d M →
      Timetable Q B u (param ha p₁ g (g+1)) A d M →
      BothTimes B u p₁ ha g k A d M P Q := by
  obtain ⟨D,d₀,_,_,ls⟩ := listed ha p₁ g hβ hβγ hγ hC hA hc avail
  have all := (Filter.eventually_all_finite (Set.finite_Iic g)).mpr
    (fun i hi => stage B u ha p₁ g k i hi hA hm s)
  filter_upwards [ls,all,ordinary B p₁ hβ hβγ hγ hC hc hA] with n list every ord P Q pl ql tp tq
  intro hn a b h L j H r t v w
  have pv : Prefix B p₁ β γ C A c P := by
    have aux := pl 0 (Nat.zero_le _)
    simpa only [param,levels_first] using aux
  have qv : Prefix B p₁ β γ C A c Q := by
    have aux := ql 0 (Nat.zero_le _)
    simpa only [param,levels_first] using aux
  exact every r.slot v.1 hn a b h L j H r t rfl (list P pl) (list Q ql)
    (ord P Q pv qv) tp tq v w

/-- Lemma (pinmoments), simultaneously over all slots, deletion stages,
graphs, eligible times, pairs of physical prefixes and orientations. -/
theorem lemma_3_5_pinmoments (B : ExtendedBackground) (hβ : 0 < β) (hβγ : β < γ)
    (hγ : γ < 1/20) :
    ∃ u : Calibration, u.available B β ∧ ∃ M : ℝ, 1 ≤ M ∧
    ∀ {α : ℝ} (ha : 0 < α) (p₁ : LocalTestParams) (g k : ℕ) {C A c d : ℝ},
    0 < C → 0 < A → 0 < c → Slots g (levels g α p₁.nu) d →
    ∀ᶠ n : ℕ in atTop, ∀ P Q : GroupSystem n,
      PrefixList B p₁ ha g β γ C A c P → PrefixList B p₁ ha g β γ C A c Q →
      BothTimes B u p₁ ha g k A d M P Q := by
  obtain ⟨u,avail⟩ := Calibration.exists_available B β
  obtain ⟨M,hm,table⟩ := timetable hβ hβγ hγ avail
  refine ⟨u,avail,M,hm,?_⟩
  intro α ha p₁ g k C A c d hC hA hc s
  obtain ⟨_,_,_,_,e⟩ := table (param ha p₁ g (g+1)) hC hA hc s.1 (s.d_lt le_rfl)
  filter_upwards [e,from_goodtimes ha p₁ g k hβ hβγ hγ hC hA hc avail hm s] with n tt est P Q pl ql
  exact est P Q pl ql (tt P (pl _ le_rfl)).1 (tt Q (ql _ le_rfl)).1

end
end CoulombR3.Section3.PinMoment
