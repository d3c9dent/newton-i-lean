import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import CoulombR3.Section2.Remainder

/-!
# Lemma `l:pack`, steps 2–4

Step 1, the path-counting recurrence, is `pack_path_recurrence` in `Remainder.lean`.
The three remaining steps are the comparisons the tree argument uses.

* **Centres.** A long chord between two radius-`64` balls separates the centres by at
  least `172`, and the two outer segments plus the chord form a present path of length
  at most `257`. Once short chords are at most `300 n A^{299}` and each pair of centres
  carries at most `A^{256}` long chords, `K(n,M₀)` forces at least `6n+1` centres.
* **Independent set.** A loopless directed graph of outdegree at most one has an
  undirected independent set of size at least one third of its vertices. From `≥ 6n`
  centres this keeps `≥ 2n`.
* **Degree-two bands.** On a tree the positive degree excess equals the number of
  leaves minus two. An excess of at most `3` produces at most three branch vertices,
  so one of the four bands `{2,7,12,17}` contains none of them.
-/

open scoped BigOperators

namespace CoulombR3
namespace Section2

/-! ## Step 2: separated centres -/

/-- Triangle inequality through the two centres: a chord of length at least `300`
whose endpoints lie in radius-`64` balls forces the centres at least `172 = 300 - 128`
apart. -/
theorem center_separation {de d1 dc d2 : ℕ}
    (htri : de ≤ d1 + dc + d2) (h1 : d1 ≤ 64) (h2 : d2 ≤ 64) (hlong : 300 ≤ de) :
    172 ≤ dc := by omega

/-- The two outer segments have length at most `128`, so with the chord the path
between the two marks has length at most `257`. -/
theorem mark_path_length : 128 + 128 + 1 = 257 := by omega

/-- Paths of length at most `257` are bounded by `A^{256}` at the inductive step. -/
theorem mark_path_recurrence (A : ℕ) (hA : 1 ≤ A) :
    1 + (A - 1) * A ^ (257 - 2) ≤ A ^ (257 - 1) :=
  pack_path_recurrence A 257 hA (by omega)

theorem choose_two_mono {a b : ℕ} (h : a ≤ b) : a.choose 2 ≤ b.choose 2 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

/-- `K(n,M₀)` chords, with the short-chord and pairwise long-chord bounds, cannot be
carried by `6n` or fewer centres. -/
theorem pack_many_centers {n M0 short long chords centers : ℕ}
    (hshort : short ≤ 300 * n * packA M0 ^ 299)
    (hlong : long ≤ centers.choose 2 * packA M0 ^ 256)
    (hadd : chords ≤ short + long) (hK : packK n M0 ≤ chords)
    (hcenters : centers ≤ 6 * n) :
    False := by
  have hchoose : centers.choose 2 ≤ (6 * n).choose 2 := choose_two_mono hcenters
  have hlong' : long ≤ (6 * n).choose 2 * packA M0 ^ 256 :=
    hlong.trans (Nat.mul_le_mul_right _ hchoose)
  have hsum : short + long ≤
      300 * n * packA M0 ^ 299 + (6 * n).choose 2 * packA M0 ^ 256 :=
    Nat.add_le_add hshort hlong'
  have htail : 300 * n * packA M0 ^ 299 + (6 * n).choose 2 * packA M0 ^ 256 <
      packK n M0 := by
    unfold packK
    omega
  exact not_lt_of_ge hK (lt_of_le_of_lt hadd (lt_of_le_of_lt hsum htail))

/-! ## Step 3: an independent set from outdegree one -/

variable {α : Type*} [DecidableEq α]

/-- One outgoing arrow of `a`, when its target still lies in `s`. -/
def packOut (s : Finset α) (f : α → Option α) (a : α) : ℕ :=
  match f a with
  | none => 0
  | some b => if b ∈ s ∧ a ≠ b then 1 else 0

/-- Incoming arrows from vertices of `s`. -/
def packIn (s : Finset α) (f : α → Option α) (a : α) : ℕ :=
  (s.filter fun b => f b = some a ∧ b ≠ a).card

/-- Undirected neighbours of `a` inside `s`. -/
def packDeg (s : Finset α) (f : α → Option α) (a : α) : ℕ :=
  (s.filter fun b => b ≠ a ∧ (f a = some b ∨ f b = some a)).card

def packAdj (f : α → Option α) (a b : α) : Prop :=
  a ≠ b ∧ (f a = some b ∨ f b = some a)

theorem packOut_le_one (s : Finset α) (f : α → Option α) (a : α) : packOut s f a ≤ 1 := by
  unfold packOut
  split
  · omega
  · split <;> omega

theorem packOut_eq_sum (s : Finset α) (f : α → Option α) (b : α) (_hb : b ∈ s) :
    packOut s f b = ∑ a ∈ s, if f b = some a ∧ b ≠ a then 1 else 0 := by
  classical
  cases hf : f b with
  | none => simp [packOut, hf]
  | some c =>
    by_cases hc : c ∈ s ∧ b ≠ c
    · have hL : packOut s f b = 1 := by simp [packOut, hf, hc]
      have hR : (∑ a ∈ s, if f b = some a ∧ b ≠ a then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single c]
        · simp [hf, hc.2]
        · intro a _ha hne
          have hcond : ¬(f b = some a ∧ b ≠ a) := by
            intro h
            exact hne (Option.some_injective _ (h.1.symm.trans hf))
          simp [hcond]
        · intro hnot
          exact (hnot hc.1).elim
      simp only [hf] at hR
      rw [hL]
      exact hR.symm
    · have hL : packOut s f b = 0 := by simp [packOut, hf, hc]
      have hR : (∑ a ∈ s, if f b = some a ∧ b ≠ a then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        by_cases h : f b = some a ∧ b ≠ a
        · rcases h with ⟨hfa, hba⟩
          have heq : a = c := Option.some_injective _ (hfa.symm.trans hf)
          subst heq
          exact (hc ⟨ha, hba⟩).elim
        · simp [h]
      simp only [hf] at hR
      rw [hL]
      exact hR.symm

theorem sum_packIn_eq_sum_packOut (s : Finset α) (f : α → Option α) :
    ∑ a ∈ s, packIn s f a = ∑ b ∈ s, packOut s f b := by
  classical
  have hL : ∑ a ∈ s, packIn s f a =
      ∑ a ∈ s, ∑ b ∈ s, (if f b = some a ∧ b ≠ a then 1 else 0) := by
    refine Finset.sum_congr rfl fun a _ha => ?_
    simp [packIn, Finset.sum_boole]
  have hR : ∑ b ∈ s, packOut s f b =
      ∑ b ∈ s, ∑ a ∈ s, (if f b = some a ∧ b ≠ a then 1 else 0) := by
    refine Finset.sum_congr rfl fun b hb => packOut_eq_sum s f b hb
  rw [hL, Finset.sum_comm, hR]

theorem out_filter_card (s : Finset α) (f : α → Option α) (a : α) :
    (s.filter fun b => b ≠ a ∧ f a = some b).card = packOut s f a := by
  classical
  cases hf : f a with
  | none =>
    have hempty : s.filter (fun b => b ≠ a ∧ f a = some b) = ∅ := by
      ext b
      simp [hf]
    simp only [hf] at hempty
    rw [hempty]
    simp [packOut, hf]
  | some c =>
    by_cases hc : c ∈ s ∧ a ≠ c
    · have hsingleton : s.filter (fun b => b ≠ a ∧ f a = some b) = {c} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_hb, _hne, heq⟩
          exact Option.some_injective _ (heq.symm.trans hf)
        · intro hbc
          subst hbc
          exact ⟨hc.1, ne_comm.mp hc.2, hf⟩
      simp only [hf] at hsingleton
      rw [hsingleton]
      simp [packOut, hf, hc, Finset.card_singleton]
    · have hempty : s.filter (fun b => b ≠ a ∧ f a = some b) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro h
        rcases h with ⟨hb, hne, heq⟩
        have hbc : b = c := Option.some_injective _ (heq.symm.trans hf)
        subst hbc
        exact hc ⟨hb, ne_comm.mp hne⟩
      simp only [hf] at hempty
      rw [hempty]
      simp [packOut, hf, hc]

theorem packDeg_le_out_add_in (s : Finset α) (f : α → Option α) (a : α) :
    packDeg s f a ≤ packOut s f a + packIn s f a := by
  classical
  let P : α → Prop := fun b => b ≠ a ∧ f a = some b
  let Q : α → Prop := fun b => b ≠ a ∧ f b = some a
  let R : α → Prop := fun b => b ≠ a ∧ (f a = some b ∨ f b = some a)
  have hsub : s.filter R ⊆ s.filter P ∪ s.filter Q := by
    intro b hb
    obtain ⟨hb, hne, hor⟩ := Finset.mem_filter.mp hb
    rcases hor with hp | hq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hne, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hne, hq⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le (s.filter P) (s.filter Q))
  have hP : (s.filter P).card = packOut s f a := out_filter_card s f a
  have hQ : (s.filter Q).card = packIn s f a := by
    simp only [packIn]
    congr 1
    ext b
    simp [Q, and_comm]
  have hR : (s.filter R).card = packDeg s f a := rfl
  rw [← hR, ← hP, ← hQ]
  exact hcard

theorem sum_packDeg_le_twice (s : Finset α) (f : α → Option α) :
    ∑ a ∈ s, packDeg s f a ≤ 2 * s.card := by
  have hdeg : ∑ a ∈ s, packDeg s f a ≤ ∑ a ∈ s, (packOut s f a + packIn s f a) :=
    Finset.sum_le_sum fun a _ => packDeg_le_out_add_in s f a
  have hsplit : ∑ a ∈ s, (packOut s f a + packIn s f a) =
      (∑ a ∈ s, packOut s f a) + ∑ a ∈ s, packIn s f a := Finset.sum_add_distrib
  have hout : ∑ a ∈ s, packOut s f a ≤ s.card := by
    have hone : ∑ a ∈ s, packOut s f a ≤ ∑ _a ∈ s, (1 : ℕ) :=
      Finset.sum_le_sum fun a _ => packOut_le_one s f a
    simpa [Finset.sum_const, mul_comm] using hone
  calc
    ∑ a ∈ s, packDeg s f a
        ≤ (∑ a ∈ s, packOut s f a) + ∑ a ∈ s, packIn s f a := hdeg.trans_eq hsplit
    _ = (∑ a ∈ s, packOut s f a) + ∑ a ∈ s, packOut s f a := by
          rw [sum_packIn_eq_sum_packOut]
    _ = 2 * ∑ a ∈ s, packOut s f a := by rw [two_mul]
    _ ≤ 2 * s.card := Nat.mul_le_mul_left _ hout

theorem exists_packDeg_le_two (s : Finset α) (f : α → Option α) (hs : s.Nonempty) :
    ∃ v ∈ s, packDeg s f v ≤ 2 := by
  by_contra h
  push Not at h
  have h3 : ∑ v ∈ s, (3 : ℕ) ≤ ∑ v ∈ s, packDeg s f v :=
    Finset.sum_le_sum fun v hv => h v hv
  have hleft : ∑ v ∈ s, (3 : ℕ) = 3 * s.card := by
    simp [Finset.sum_const, mul_comm]
  have hle := sum_packDeg_le_twice s f
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  omega

/-- Delete a vertex of undirected degree at most `2` and its neighbours. Repeating
this on a functional digraph yields an independent set at least a third as large. -/
theorem pack_independent_set (s : Finset α) (f : α → Option α) :
    ∃ t ⊆ s, s.card ≤ t.card * 3 ∧ ∀ a ∈ t, ∀ b ∈ t, ¬packAdj f a b := by
  classical
  suffices H : ∀ n, ∀ s : Finset α, s.card = n →
      ∃ t ⊆ s, n ≤ t.card * 3 ∧ ∀ a ∈ t, ∀ b ∈ t, ¬packAdj f a b by
    exact H s.card s rfl
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ s : Finset α, s.card = n →
      ∃ t ⊆ s, n ≤ t.card * 3 ∧ ∀ a ∈ t, ∀ b ∈ t, ¬packAdj f a b) n ?_
  intro n ih s hn
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : s = ∅ := Finset.card_eq_zero.mp hn
    subst hempty
    exact ⟨∅, by simp, by simp, fun a ha => by simp at ha⟩
  · have hs : s.Nonempty := by
      apply Finset.card_pos.mp
      rw [hn]
      exact Nat.pos_of_ne_zero hn0
    obtain ⟨v, hv, hdeg⟩ := exists_packDeg_le_two s f hs
    let neigh := s.filter fun b => b ≠ v ∧ (f v = some b ∨ f b = some v)
    have hneigh : neigh.card = packDeg s f v := rfl
    have hvnot : v ∉ neigh := by
      intro hvmem
      have := (Finset.mem_filter.mp hvmem).2.1
      exact this rfl
    let removed := insert v neigh
    have hrem : removed.card = neigh.card + 1 := Finset.card_insert_of_notMem hvnot
    have hremle : removed.card ≤ 3 := by omega
    have hremsub : removed ⊆ s := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hv
      · exact (Finset.mem_filter.mp hx).1
    let s' := s \ removed
    have hs'card : s'.card = s.card - removed.card := by
      rw [Finset.card_sdiff]
      have hinter : removed ∩ s = removed := by
        ext x
        simp only [Finset.mem_inter]
        constructor
        · exact And.left
        · intro hx
          exact ⟨hx, hremsub hx⟩
      rw [hinter]
    have hs'lt : s'.card < n := by
      have hpos : 0 < removed.card := by simp [hrem]
      omega
    obtain ⟨t', ht'sub, ht'card, ht'ind⟩ := ih s'.card hs'lt s' rfl
    have hvnew : v ∉ t' := by
      intro hv'
      have : v ∈ s' := ht'sub hv'
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self v neigh)
    refine ⟨insert v t', ?_, ?_, ?_⟩
    · rw [Finset.insert_subset_iff]
      exact ⟨hv, ht'sub.trans (show s' ⊆ s from Finset.sdiff_subset)⟩
    · rw [Finset.card_insert_of_notMem hvnew]
      have hthree : s.card ≤ s'.card + 3 := by
        have hle : removed.card ≤ 3 := hremle
        omega
      omega
    · intro a ha b hb hadj
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact hadj.1 rfl
        · have hb' : b ∈ s' := ht'sub hb
          have hbn : b ∉ removed := (Finset.mem_sdiff.mp hb').2
          have hbadj : b ∈ neigh := by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb').1, ?_⟩
            exact ⟨hadj.1.symm, hadj.2⟩
          exact hbn (Finset.mem_insert_of_mem hbadj)
      · rcases hb with rfl | hb
        · have ha' : a ∈ s' := ht'sub ha
          have han : a ∉ removed := (Finset.mem_sdiff.mp ha').2
          have haadj : a ∈ neigh := by
            refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha').1, ?_⟩
            exact ⟨hadj.1, by simpa [or_comm] using hadj.2⟩
          exact han (Finset.mem_insert_of_mem haadj)
        · exact ht'ind a ha b hb hadj

/-- From `≥ 6n` centres the independent set still has size `≥ 2n`. -/
theorem pack_independent_set_large (n : ℕ) (s : Finset α) (f : α → Option α)
    (hs : 6 * n ≤ s.card) :
    ∃ t ⊆ s, 2 * n ≤ t.card ∧ ∀ a ∈ t, ∀ b ∈ t, ¬packAdj f a b := by
  obtain ⟨t, ht, hcard, hind⟩ := pack_independent_set s f
  refine ⟨t, ht, ?_, hind⟩
  have hthird : 2 * n ≤ s.card / 3 := pack_independent_size n s.card hs
  have hmul : s.card ≤ 3 * t.card := by rw [mul_comm]; exact hcard
  have hdiv : s.card / 3 ≤ t.card := Nat.div_le_of_le_mul hmul
  exact hthird.trans hdiv

/-! ## Step 4: degree-two bands -/

/-- Positive part of `deg - 2`. -/
def excessPos (d : ℕ) : ℕ := if 2 ≤ d then d - 2 else 0

/-- The deficit `2 - deg` on vertices of degree at most one. -/
def excessNeg (d : ℕ) : ℕ := if d ≤ 1 then 2 - d else 0

theorem excess_balance (d : ℕ) : excessPos d + 2 = d + excessNeg d := by
  unfold excessPos excessNeg
  by_cases h2 : 2 ≤ d
  · have h1 : ¬d ≤ 1 := by omega
    simp [h2, h1]
  · have h1 : d ≤ 1 := by omega
    simp [h2, h1]
    omega

omit [DecidableEq α] in
/-- On a tree, `∑ (deg - 2)_+ + 2` equals the number of leaves. -/
theorem tree_excess_eq_leaves {deg : α → ℕ} (s : Finset α)
    (hsum : ∑ v ∈ s, deg v = 2 * (s.card - 1))
    (hpos : ∀ v ∈ s, 1 ≤ deg v) (hcard : 2 ≤ s.card) :
    ∑ v ∈ s, excessPos (deg v) + 2 = (s.filter fun v => deg v = 1).card := by
  classical
  have hterm : ∀ v ∈ s, excessPos (deg v) + 2 = deg v + excessNeg (deg v) :=
    fun v _ => excess_balance (deg v)
  have hconst : ∑ v ∈ s, (2 : ℕ) = 2 * s.card := by
    simp [Finset.sum_const, mul_comm]
  have hbal : ∑ v ∈ s, excessPos (deg v) + 2 * s.card =
      ∑ v ∈ s, deg v + ∑ v ∈ s, excessNeg (deg v) := by
    calc
      ∑ v ∈ s, excessPos (deg v) + 2 * s.card
          = ∑ v ∈ s, (excessPos (deg v) + 2) := by
            rw [Finset.sum_add_distrib, hconst]
      _ = ∑ v ∈ s, (deg v + excessNeg (deg v)) := Finset.sum_congr rfl hterm
      _ = ∑ v ∈ s, deg v + ∑ v ∈ s, excessNeg (deg v) := Finset.sum_add_distrib
  have hneg : ∀ v ∈ s, excessNeg (deg v) = if deg v = 1 then 1 else 0 := by
    intro v hv
    have hv1 : 1 ≤ deg v := hpos v hv
    unfold excessNeg
    by_cases h1 : deg v = 1
    · simp [h1]
    · have hge : 2 ≤ deg v := by omega
      simp [hge, h1]
  have hleaf : ∑ v ∈ s, excessNeg (deg v) = (s.filter fun v => deg v = 1).card := by
    rw [Finset.sum_congr rfl hneg]
    simp [Finset.sum_boole]
  have hre : ∑ v ∈ s, excessPos (deg v) + 2 * s.card =
      2 * (s.card - 1) + (s.filter fun v => deg v = 1).card := by
    rw [hbal, hsum, hleaf]
  omega

/-- At least `n` of `m ≥ 2n` disjoint balls have excess at most `3`, since
`4(m - n + 1) > 2m - 1`. -/
theorem exists_many_light_balls {excess : α → ℕ} (balls : Finset α) (n : ℕ)
    (hm : 2 * n ≤ balls.card)
    (hsum : ∑ i ∈ balls, excess i ≤ 2 * balls.card - 1) :
    n ≤ (balls.filter fun i => excess i ≤ 3).card := by
  classical
  by_cases hn0 : n = 0
  · simp [hn0]
  have hn : 1 ≤ n := by omega
  let light := balls.filter fun i => excess i ≤ 3
  let heavy := balls.filter fun i => 4 ≤ excess i
  by_contra hlt
  have hlight : light.card ≤ n - 1 := by
    have : light.card < n := by simpa [light] using hlt
    omega
  have hsplit : balls = light ∪ heavy := by
    ext i
    simp only [light, heavy, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      by_cases h3 : excess i ≤ 3
      · exact Or.inl ⟨hi, h3⟩
      · exact Or.inr ⟨hi, by omega⟩
    · intro h
      rcases h with ⟨hi, _⟩ | ⟨hi, _⟩
      · exact hi
      · exact hi
  have hdisj : Disjoint light heavy := by
    rw [Finset.disjoint_left]
    intro i hi hhi
    have h3 := (Finset.mem_filter.mp hi).2
    have h4 := (Finset.mem_filter.mp hhi).2
    omega
  have hcard : balls.card = light.card + heavy.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hheavy : balls.card - n + 1 ≤ heavy.card := by omega
  have hfour : 4 * heavy.card ≤ ∑ i ∈ heavy, excess i := by
    have hge : ∀ i ∈ heavy, 4 ≤ excess i := fun i hi => (Finset.mem_filter.mp hi).2
    have := Finset.sum_le_sum hge
    simpa [Finset.sum_const, mul_comm] using this
  have hsub : ∑ i ∈ heavy, excess i ≤ ∑ i ∈ balls, excess i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => (Finset.mem_filter.mp hi).1) (fun _ _ _ => Nat.zero_le _)
  have hgt := pack_excess_split balls.card n hn hm
  have hmul : 4 * (balls.card - n + 1) ≤ 4 * heavy.card :=
    Nat.mul_le_mul_left 4 hheavy
  omega

omit [DecidableEq α] in
theorem branch_card_le_excess {excess : α → ℕ} (s : Finset α)
    (hbranch : ∀ v ∈ s, 1 ≤ excess v) (hsum : ∑ v ∈ s, excess v ≤ 3) :
    s.card ≤ 3 := by
  have hone : s.card ≤ ∑ v ∈ s, excess v := by
    have h3 : ∑ v ∈ s, (1 : ℕ) ≤ ∑ v ∈ s, excess v := Finset.sum_le_sum hbranch
    simpa [Finset.sum_const, mul_comm] using h3
  omega

/-- The four disjoint bands used inside a radius-`32` ball. -/
def packBands : Finset ℕ := {2, 7, 12, 17}

theorem pack_band_separated {b1 b2 : ℕ} (h1 : b1 ∈ packBands) (h2 : b2 ∈ packBands)
    (hlt : b1 < b2) : b1 + 4 < b2 := by
  simp only [packBands, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | h1
  · rcases h2 with rfl | h2
    · omega
    · rcases h2 with rfl | h2
      · omega
      · rcases h2 with rfl | h2
        · omega
        · omega
  · rcases h1 with rfl | h1
    · rcases h2 with rfl | h2
      · omega
      · rcases h2 with rfl | h2
        · omega
        · rcases h2 with rfl | h2
          · omega
          · omega
    · rcases h1 with rfl | h1
      · rcases h2 with rfl | h2
        · omega
        · rcases h2 with rfl | h2
          · omega
          · rcases h2 with rfl | h2
            · omega
            · omega
      · rcases h2 with rfl | h2
        · omega
        · rcases h2 with rfl | h2
          · omega
          · rcases h2 with rfl | h2
            · omega
            · omega

/-- At most three branch vertices cannot meet all four bands. -/
theorem exists_clear_pack_band (branches : Finset ℕ) (hb : branches.card ≤ 3) :
    ∃ b ∈ packBands, ∀ k ∈ branches, ¬(b ≤ k ∧ k ≤ b + 4) := by
  by_contra h
  push Not at h
  obtain ⟨k2, hk2, h2lo, h2hi⟩ := h 2 (by simp [packBands])
  obtain ⟨k7, hk7, h7lo, h7hi⟩ := h 7 (by simp [packBands])
  obtain ⟨k12, hk12, h12lo, h12hi⟩ := h 12 (by simp [packBands])
  obtain ⟨k17, hk17, h17lo, h17hi⟩ := h 17 (by simp [packBands])
  have d27 : k2 ≠ k7 := by omega
  have d212 : k2 ≠ k12 := by omega
  have d217 : k2 ≠ k17 := by omega
  have d712 : k7 ≠ k12 := by omega
  have d717 : k7 ≠ k17 := by omega
  have d1217 : k12 ≠ k17 := by omega
  have h17 : ({k17} : Finset ℕ).card = 1 := Finset.card_singleton _
  have h12 : ({k12, k17} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [d1217]), h17]
  have h7 : ({k7, k12, k17} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [d712, d717]), h12]
  have hcard : ({k2, k7, k12, k17} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [d27, d212, d217]), h7]
  have hsub : ({k2, k7, k12, k17} : Finset ℕ) ⊆ branches := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hk2
    · exact hk7
    · exact hk12
    · exact hk17
  have : 4 ≤ branches.card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  omega

end Section2
end CoulombR3
