import CoulombR3.Section3.PinsPowers
open SimpleGraph MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CoulombR3.Section3.Pins
open Section1 Section2
noncomputable section
set_option maxHeartbeats 720000

open Section2.Repeat Section2.Sync
variable {n : ℕ} {P : GroupSystem n}



namespace Powers
variable {g : ℕ} {α : ℝ}

/-- The listed local tests differ only in ν. -/
def param (ha : 0 < α) (p : LocalTestParams) (g i : ℕ) : LocalTestParams :=
  { p with
    nu := levels g α p.nu i
    hnu_pos := levels_pos ha p.hnu_pos g i
    hnu_lt := ((decrease ha p.hnu_pos g).antitone (Nat.zero_le i)).trans_lt p.hnu_lt }

lemma wide_anti (ha : 0 < α) {x : ℝ} (hx : 0 < x) (g : ℕ) :
    StrictAnti (wide g α x) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  change fine g α x j / 100000 < _
  obtain ⟨p,h,_⟩ := fine_bounds ha hx g j
  linarith

lemma wide_first (g : ℕ) (α x : ℝ) : wide g α x 0 = x/10^8 := rfl
lemma levels_first (g : ℕ) (α x : ℝ) : levels g α x 0 = x := rfl

attribute [local irreducible] wide levels fine size

lemma tests (g : ℕ) (ha : 0 < α) (p : LocalTestParams) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ k : ℕ, ∀ i ≤ g, ∀ j < count g,
      let x := levels g α p.nu i
      let b := wide g α x j
      let a := fine g α x j
      0 < a ∧ a < α ∧ b₀ ≤ b ∧ 0 < b ∧ b < p.lam/10 ∧ size g b ≤ k ∧
        a < b ∧ a*(size g b : ℝ) < min α (1/100) := by
  let J := Finset.range (g+1) ×ˢ Finset.range (count g)
  let b := fun y : ℕ × ℕ => wide g α (levels g α p.nu y.1) y.2
  have z : J.Nonempty := ⟨(0,0),by simp [J,count]⟩
  obtain ⟨u,_,lo⟩ := J.exists_min_image b z
  refine ⟨b u,wide_pos ha (levels_pos ha p.hnu_pos g u.1) g u.2,J.sup (fun y => size g (b y)),?_⟩
  intro i hi j hj x B a
  have m : (i,j) ∈ J := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr hj⟩
  have xp : 0 < x := levels_pos ha p.hnu_pos g i
  obtain ⟨ap,ab,aa,prod⟩ := fine_bounds ha xp g j
  refine ⟨ap,aa,lo (i,j) m,wide_pos ha xp g j,?_,Finset.le_sup (f:=fun y => size g (b y)) m,ab,prod⟩
  have le : x ≤ p.nu := ((decrease ha p.hnu_pos g).antitone (Nat.zero_le i)).trans_eq (levels_first ..)
  refine ((wide_anti ha xp g).antitone (Nat.zero_le j)).trans_lt ?_
  rw [wide_first]
  linarith only [le,p.hlam_pos,p.hnu_lt]

theorem ordered (g : ℕ) (ha : 0 < α) (p : LocalTestParams) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d : ℝ, 0 < d → d < d₀ →
        Slots g (levels g α p.nu) d ∧
        ∀ i ≤ g, ∃ L : CoordPowers (count g), L.G = g ∧
          L.ν = (param ha p g i).nu ∧ L.ν' = (param ha p g (i+1)).nu ∧ L.ε = ε ∧
          (∀ j, L.a j = fine g α L.ν j ∧ L.b j = wide g α L.ν j) := by
  have h := levels_pos ha p.hnu_pos g (g+1)
  refine ⟨_,h,?_⟩
  intro ε he he'
  refine ⟨_,div_pos h (by norm_num : (0:ℝ) < 100000),?_⟩
  intro d hd hd'
  exact ⟨slots ha p.hnu_pos hd hd',fun i hi =>
    ⟨list ha p.hnu_pos he he' i hi,rfl,rfl,rfl,rfl,fun j => ⟨rfl,rfl⟩⟩⟩
end Powers


end
end CoulombR3.Section3.Pins
