import NewtonI.Reduce.Physical
import CoulombR3.Section2.ReducePaper

/- Adapted from CoulombR3.Section2.ReducePhysical and ReducePaper.
Only the graph construction is shared. Fusion, weight floors, quantiles
and neighbour comparisons are supplied by Newtonian physical trials. -/
open Filter SimpleGraph Set
open scoped Classical Sym2
namespace NewtonI.Forest
open CoulombR3.Section1 CoulombR3.Section2 Physical Timing
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section2.Sync
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500
variable {Z : Cover.Family} (R : Trial Z)

/-- The local profile and the rank budget accompany the very same
reduction. This lets the pin construction bound the cycles of its batches. -/
theorem proposition_reduce_profile {m g k : ℕ} {δ α b₀ : ℝ} (s : R.Stopped)
    {D : SimpleGraph (Fin Z.n)} (H : ConnStampedSubgraph D (Fin m))
    (F : Finset (Sym2 (Fin Z.n))) (rank : stampedRank F H.1 < g)
    (M : SimpleGraph H.1.sub.verts) (sub : M ≤ H.1.sub.coe)
    (fuse : ∀ u v, M.Adj u v →
      R.G.fuse R.L (R.label s(u.val,v.val)))
    (hd : 0 < δ) (hs : δ < 1/10) (hp : 0 < α)
    (γ β : ℕ → ℝ) (sc : ∀ i, i < 2*g → 0 < γ i ∧ γ i < α ∧ b₀ ≤ β i ∧
      0 < β i ∧ β i < R.L.lam/10 ∧ size g (β i) ≤ k)
    (tree : ∀ J : D.Subgraph, J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ k →
      ∏ e ∈ edges J, R.eventW e ≤ R.N^(1+δ))
    (safe : ∀ i, i < 2*g → ¬ Test (· < ·) ⊤
      R.eventQ
      R.eventW
      (size g (β i)) (R.N^(-γ i)) (R.N^(β i)) (R.N^(-(2*γ i)))) :
    let w := R.eventW
    let W := w ∘ embedEdge H.1.sub
    let Q := R.eventQ ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    let a := fun i => R.N^(-γ i)
    let b := fun i => R.N^(β i)
    graphNullity G < g ∧ Profile G M W Q g R.N δ a b γ β ∧
    Matching M ∧
    (∃ L : List (Sym2 H.1.sub.verts), L.Nodup ∧ L.length < 2*g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree ∧ ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
        Sealed G M W Q R.N a b γ 0 L z) ∧
    ∀ (I : D.Subgraph) (J : G.Subgraph) (η : ℝ), η < 1/100 →
      Ended R.N η α b₀ w g k I (J.map H.1.sub.hom) →
      (∀ e ∈ cyclicEdgesOutside (J.map H.1.sub.hom) H, R.N^(-(4*α)) ≤ w e) →
      ∀ (o : J.verts) (r : Option (Sym2 J.verts)),
      (∀ e, r = some e → e ∈ cyclic J.coe ∧ W (embedEdge J e) ≤ R.N^(2*R.L.lam)) →
      SeedResult G J o M W a b γ Q R.N g r := by
  intro w W Q G a b
  have c : G.Connected := (show H.1.sub.Connected from H.2).coe
  have rk : graphNullity G < g := by
    apply lt_of_le_of_lt _ rank
    unfold graphNullity
    rw [card_connectedComponent_eq_one_iff.mpr c]
    unfold G stampedRank edgeCount vertexCount
    rw [coe_edgeSet_ncard,Nat.card_coe_set_eq]; omega
  obtain ⟨mt,peak,heavy,_⟩ := physical_selected R s H F rank M sub fuse none a b
  have l := R.L.hlam_lt
  norm_num at l
  have upper (i) (hi : i < 2*g) : β i < 1 ∧ β i ≤ 2*R.L.lam := by
    have t := (sc i hi).2.2.2.2.1
    constructor <;> linarith [R.L.hlam_pos]
  have hk (i) (hi : i < 2*g) : 8 ≤ k ∧ ⌈2/β i⌉₊+1 ≤ k := by
    obtain ⟨_,_,_,bp,_,sz⟩ := sc i hi
    have bu := (upper i hi).1
    have t : (1:ℝ) ≤ ((g:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) g]
    have z : 2/β i + 8 ≤ 10^4*((g:ℝ)+1)^2/β i := by
      apply (le_div_iff₀ bp).mpr
      rw [add_mul,div_mul_cancel₀ _ bp.ne']; linarith
    have r := z.trans (Nat.le_ceil _)
    have u : (8:ℝ) ≤ (size g (β i) : ℝ) := le_trans (by linarith [show 0 < 2/β i by positivity]) r
    have v : (⌈2/β i⌉₊ : ℝ) + 1 ≤ (size g (β i) : ℝ) :=
      le_trans (by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2/β i by positivity)]) r
    constructor
    · exact le_trans (by exact_mod_cast u) sz
    exact le_trans (by exact_mod_cast v) sz
  have profile : Profile G M W Q g R.N δ a b γ β := by
    intro i hi
    obtain ⟨ap,_,_,bp,_,_⟩ := sc i hi
    obtain ⟨bu,bl⟩ := upper i hi
    refine ⟨bp,bu,rfl,Real.rpow_le_rpow_of_exponent_le R.one (by linarith : -γ i ≤ β i),
      fun e he => lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le R.one bl) (heavy e he),?_⟩
    apply pull_scale (G:=D) (w:=w) (q:=fun e => R.eventQ e) _ H.1.sub
    refine ⟨fun J co ac sz => tree J co ac (sz.trans (hk i hi).2),?_⟩
    rintro ⟨C,l,n,z,t⟩
    apply safe i hi
    refine ⟨C,loop_mono le_top l,n,z,?_⟩
    rcases t with u|⟨J,c,m,r,j,f⟩
    · exact .inl u
    exact .inr ⟨asSub le_top J,⟨c.coe⟩,m,r,j,f⟩
  refine ⟨rk,profile,mt,?_,?_⟩
  · obtain ⟨L,s,n,len,m,ac,t⟩ := scheduled_forest c sub W (protected_peak peak) none a b 0
    exact ⟨L,n,by omega,m,ac,t,seal_plain sub mt R.G.N_one hd hs rk profile (by omega) s⟩
  intro I J η hu done present o r pr
  apply seed_bound c o M sub W a b R.G.N_one hp hd hs (transfer_seed J hp done) rk
    (hk 0 (by omega)).1 (transfer_present H J present) peak (β:=β) (lam:=R.L.lam)
    _ _ (fun i hi => (upper i hi).2) r pr
  · intro i hi
    obtain ⟨_,ag,bb,_,_,sz⟩ := sc i hi
    obtain ⟨bp,bu,eq,ab,_,safe⟩ := profile i hi
    exact ⟨ag,bb,bp,bu,sz,rfl,eq,ab,safe⟩
  intro e he
  refine ⟨heavy e he,?_⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact (Real.rpow_lt_rpow_of_exponent_lt R.G.N_one
      (by linarith [R.L.hnu_lt] : η < 1/3-5*R.L.nu)).trans_le ((R.proposition_local s).fusion _ (fuse u v he)).2.1

theorem proposition_reduce {m g k : ℕ} {δ α b₀ : ℝ} (s : R.Stopped)
    {D : SimpleGraph (Fin Z.n)} (H : ConnStampedSubgraph D (Fin m))
    (F : Finset (Sym2 (Fin Z.n))) (rank : stampedRank F H.1 < g)
    (M : SimpleGraph H.1.sub.verts) (sub : M ≤ H.1.sub.coe)
    (fuse : ∀ u v, M.Adj u v →
      R.G.fuse R.L (R.label s(u.val,v.val)))
    (hd : 0 < δ) (hs : δ < 1/10) (hp : 0 < α)
    (γ β : ℕ → ℝ) (sc : ∀ i, i < 2*g → 0 < γ i ∧ γ i < α ∧ b₀ ≤ β i ∧
      0 < β i ∧ β i < R.L.lam/10 ∧ size g (β i) ≤ k)
    (tree : ∀ J : D.Subgraph, J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ k →
      ∏ e ∈ edges J, R.eventW e ≤ R.N^(1+δ))
    (safe : ∀ i, i < 2*g → ¬ Test (· < ·) ⊤
      R.eventQ
      R.eventW
      (size g (β i)) (R.N^(-γ i)) (R.N^(β i)) (R.N^(-(2*γ i)))) :
    let w := R.eventW
    let W := w ∘ embedEdge H.1.sub
    let Q := R.eventQ ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    let a := fun i => R.N^(-γ i)
    let b := fun i => R.N^(β i)
    Matching M ∧
    (∃ L : List (Sym2 H.1.sub.verts), L.Nodup ∧ L.length < 2*g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree ∧ ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
        Sealed G M W Q R.N a b γ 0 L z) ∧
    ∀ (I : D.Subgraph) (J : G.Subgraph) (η : ℝ), η < 1/100 →
      Ended R.N η α b₀ w g k I (J.map H.1.sub.hom) →
      (∀ e ∈ cyclicEdgesOutside (J.map H.1.sub.hom) H, R.N^(-(4*α)) ≤ w e) →
      ∀ (o : J.verts) (r : Option (Sym2 J.verts)),
      (∀ e, r = some e → e ∈ cyclic J.coe ∧ W (embedEdge J e) ≤ R.N^(2*R.L.lam)) →
      SeedResult G J o M W a b γ Q R.N g r :=
  (proposition_reduce_profile R s H F rank M sub fuse hd hs hp γ β sc tree safe).2.2

end
end NewtonI.Forest
