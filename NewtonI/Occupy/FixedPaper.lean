import NewtonI.Occupy.FixedKernel

/-!
# A uniform form of the pair kernel lemma

The size parameter D only depends on the background, the chosen settings
and the fixed test distortion K. The estimate covers every comparison
path satisfying the prescribed error bound on the entire prefix. The
specialization to the original path interface uses the same coefficient.
-/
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


/-- The first dyadic range includes its rightmost interval. -/
lemma dyadic_ordinary {M : ℝ} (v : o = some g) (h : M ≤ 1/2 - iota)
    (w : P.G.w g ≤ 2*P.N^M) : ordinary P o e := by
  intro g' v' _
  rw [← Option.some.inj (v.symm.trans v')]
  exact Or.inl (w.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le P.one h) (by norm_num)))

structure Estimate (B : Coarse.Kit) (P : Trial A) (K μ C : ℝ)
    (S : Set (Fin A.n)) (o : Option (Physical.Edge A.n)) : Prop where
  all : ∀ {i j} {X Y : ℝ → PhasePoint}, i ∈ S → j ∈ S → i ≠ j →
    Close B P K μ i X → Close B P K μ j Y → ∀ s ≤ P.P.s,
    Speed B P X Y C 1 ∧ Tight B X Y s (thick μ P.N) (thin μ P.N) (C*P.N^(1/3:ℝ))
  direct : ∀ {i j : Fin A.n} {X Y : ℝ → PhasePoint} {e : Physical.Edge A.n} {p q : ℝ},
    i ∈ S → j ∈ S → key e = s(i,j) → some e ≠ o →
    ordinary P o e →
    Test P i j K p q → Close B P K μ i X → Close B P K μ j Y → ∀ s ≤ P.P.s,
    base μ P.N ≤ p*q ∧ Strong B P μ C X Y s q
  fixed : ∀ {i j : Fin A.n} {X Y : ℝ → PhasePoint} {g : Physical.Edge A.n} {Q : ℝ},
    o = some g → key g = s(i,j) → 0 < Q → P.G.Q g ≤ Q → Q ≤ 2*P.G.Q g →
    Close B P K μ i X → Close B P K μ j Y → ∀ s ≤ P.P.s, Strong B P μ C X Y s Q
  crown : ∀ {i j z} {e f g : Physical.Edge A.n} {p q u v Q : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    key e = s(i,j) → some e ≠ o → Test P i j K p q →
    key f = s(j,z) → some f ≠ o → Test P j z K u v →
    o = some g → key g = s(i,z) → Q ≤ 2*P.G.Q g →
    paysFast C μ P.N Q p q ∨ paysFast C μ P.N Q u v
  adjacent : ∀ {i j z} {e f : Physical.Edge A.n} {p q u v : ℝ}, i ∈ S → j ∈ S → z ∈ S →
    key e = s(i,j) → some e ≠ o → Test P i j K p q →
    key f = s(i,z) → some f ≠ o → Test P i z K u v → j ≠ z →
    (∀ g, o = some g → i ≠ g.l ∧ i ≠ g.r) →
    base μ P.N ≤ p*q ∨ base μ P.N ≤ u*v

lemma estimate [Short B] (R : Scale bg P K μ D) (field : Field bg P μ S o) :
    Estimate B P K μ (cost D) S o := by
  constructor
  · intro i j X Y a b h x y s hs
    exact crude R field a b h x y hs
  · intro i j X Y e p q a b w m rule z x y s hs
    have t := touch w a b
    have l := isolate R field t m rule
    obtain ⟨d,pay⟩ := balance R (field.edge e (.inl t.1) m) l (z.label w)
    exact ⟨pay,strong R w l x y hs d⟩
  · intro i j X Y g Q v w _ lo hi a b s hs
    have h := (field.apex g v).2
    exact strong R w ⟨h.pair,h.shallow⟩ a b hs (balance_hinge R lo hi)
  · intro i j z e f g p q u v Q x a d w m t w' m' t' v₀ gi uq
    have wa : key e = s(j,i) := w.trans Sym2.eq_swap
    exact (triangle gi wa w' (field.apex g v₀).2.pair.2).imp
      (fast R field x a w m t v₀ uq) (fast R field a d w' m' t' v₀ uq)
  intro i j z e f p q u v x a b w m t w' m' t' ne ex
  exact (field.paired x a b w w' ne m m' ex).imp
    (paid field R.fit x a w m t) (paid field R.fit x b w' m' t')

lemma close_of_admit (h : 1 ≤ K) (a : Admit B P μ i X) : Close B P K μ i X :=
  ⟨a.motion.cont,a.close.weaken (le_mul_of_one_le_left (Real.rpow_nonneg P.nn.le _) h)⟩

lemma Estimate.toPairKernel (a : Estimate B P K μ C S o) (h : 1 ≤ K) :
    PairKernel B P K μ C S o := by
  refine ⟨?_,?_,?_,a.crown,a.adjacent⟩
  · intro i j X Y u v ne x y
    exact a.all u v ne (close_of_admit h x) (close_of_admit h y)
  · intro i j X Y e p q u v w m rule t x y
    refine a.direct u v w m ?_ t (close_of_admit h x) (close_of_admit h y)
    intro g r adj
    rcases rule with l|l
    · exact Or.inl ((l g r).trans (le_mul_of_one_le_left
        (Real.rpow_nonneg P.nn.le _) one_le_two))
    exact Or.inr ((l g r).resolve_left (not_not.mpr adj))
  intro i j X Y g Q r w v lo hi x y
  exact a.fixed r w v lo hi (close_of_admit h x) (close_of_admit h y)

lemma coefficient_pos (bg : Physical.Background) (a : Settings) (K : ℝ) :
    0 < cost (size bg a K) := by
  have d : 0 < size bg a K := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_left ..)
  unfold cost
  positivity

/-- One coefficient and one threshold cover all histories, scales and short intervals. -/
theorem l_pairkernel_uniform (bg : Physical.Background) (he : 0 < err) (hk : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err he → P.Stopped →
      ∀ μ, mu₁ ≤ μ → μ ≤ mu₀ →
      ∀ (S : Set (Fin A.n)) (o : Option (Physical.Edge A.n)),
        (∀ f : Physical.Edge A.n, (f.l ∈ S ∨ f.r ∈ S) → some f ≠ o → P.G.w f ≤ P.N^μ) →
        (∀ g, o = some g → μ = mu₁ ∧ Hinge P g) →
        ∀ (B : Coarse.Kit) [Short B], Estimate B P K μ C S o ∧ PairKernel B P K μ C S o := by
  refine ⟨_,coefficient_pos bg (qChoice bg err he) K,?_⟩
  filter_upwards [eventual bg he hk] with n u
  intro A h P q st μ l m S o w a B hB
  have R := u h P q st μ l m
  have t := estimate (B:=B) R (S:=S) (o:=o) ⟨R.room,w,a⟩
  exact ⟨t,t.toPairKernel hk⟩

/-- For a terminal graph in the growth algorithm the edge hypothesis is
needed only on its own edges. -/
theorem l_pairkernel_graph (bg : Physical.Background) (he : 0 < err) (hk : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {A : Cover.Family}, Matches bg A n →
      ∀ P : Trial A, P.q = qChoice bg err he → P.Stopped →
      ∀ μ, mu₁ ≤ μ → μ ≤ mu₀ →
      ∀ (H : (Complete A.n).Subgraph) (o : Option (Physical.Edge A.n)),
        Seed.Halt P bg H →
        (∀ f : Physical.Edge A.n, key f ∈ H.edgeSet → some f ≠ o → P.G.w f ≤ P.N^μ) →
        (∀ g, o = some g → μ = mu₁ ∧ Hinge P g) →
        ∀ (B : Coarse.Kit) [Short B],
          Estimate B P K μ C H.verts o ∧ PairKernel B P K μ C H.verts o := by
  refine ⟨_,coefficient_pos bg (qChoice bg err he) K,?_⟩
  filter_upwards [eventual bg he hk] with n u
  intro A h P q st μ l m H o stop w a B hB
  have R := u h P q st μ l m
  have t := estimate (B:=B) R (boundary R.room stop w a)
  exact ⟨t,t.toPairKernel hk⟩

end
end NewtonI.TwoChords.Residence.Fixed
