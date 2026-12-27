import CoulombR3.Section2.ReduceTransfer
import CoulombR3.Section2.ReducePhysical
import CoulombR3.Section2.SyncEndpoint
import CoulombR3.Section2.DominantTrees
open Filter SimpleGraph Set
open scoped Classical
namespace CoulombR3.Section2.Reduction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {A J : G.Subgraph}
noncomputable section

open Sync CoulombR3.Section1 MeasureTheory
set_option maxHeartbeats 4000000
namespace Blocks
variable {D M : SimpleGraph V}
local instance (priority := high) totalEq (D M : SimpleGraph V) : DecidableEq (Live D M) :=
  fun x y => Classical.propDecidable (x = y)

variable {K : Finset (Live D M)}

variable {n : ℕ} {P : GroupSystem n}

theorem proposition_2_11_reduce {m g k : ℕ} {B : ExtendedBackground} {p : LocalTestParams}
    {A ε C d δ α b₀ : ℝ} (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (np : 1 < P.N)
    (localData : PhysicalLocalConclusion P B p A ε C d)
    {D : SimpleGraph (Fin n)} (H : ConnStampedSubgraph D (Fin m))
    (F : Finset (Sym2 (Fin n))) (rank : stampedRank F H.1 < g)
    (M : SimpleGraph H.1.sub.verts) (sub : M ≤ H.1.sub.coe)
    (fuse : ∀ u v, M.Adj u v →
      (labels hn hc s(u.val,v.val)).initialScale ≤ P.N^(-(1/3:ℝ)+p.nu))
    (hd : 0 < δ) (hs : δ < 1/10) (hp : 0 < α)
    (γ β : ℕ → ℝ) (sc : ∀ i, i < 2*g → 0 < γ i ∧ γ i < α ∧ b₀ ≤ β i ∧
      0 < β i ∧ β i < p.lam/10 ∧ size g (β i) ≤ k)
    (tree : ∀ J : D.Subgraph, J.Connected → J.coe.IsAcyclic → J.edgeSet.ncard ≤ k →
      ∏ e ∈ edges J, mass B.T B.Tbar A (labels hn hc e) ≤ P.N^(1+δ))
    (safe : ∀ i, i < 2*g → ¬ Test (· < ·) ⊤
      (fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁)
      (fun e => mass B.T B.Tbar A (labels hn hc e))
      (size g (β i)) (P.N^(-γ i)) (P.N^(β i)) (P.N^(-(2*γ i)))) :
    let w := fun e => mass B.T B.Tbar A (labels hn hc e)
    let W := w ∘ embedEdge H.1.sub
    let Q := (fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁) ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    let a := fun i => P.N^(-γ i)
    let b := fun i => P.N^(β i)
    Matching M ∧
    (∃ L : List (Sym2 H.1.sub.verts), L.Nodup ∧ L.length < 2*g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree ∧ ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
        Sealed G M W Q P.N a b γ 0 L z) ∧
    ∀ (I : D.Subgraph) (J : G.Subgraph) (η : ℝ), η < 1/100 →
      Ended P.N η α b₀ w g k I (J.map H.1.sub.hom) →
      (∀ e ∈ cyclicEdgesOutside (J.map H.1.sub.hom) H, P.N^(-(4*α)) ≤ w e) →
      ∀ (o : J.verts) (r : Option (Sym2 J.verts)),
      (∀ e, r = some e → e ∈ cyclic J.coe ∧ W (embedEdge J e) ≤ P.N^(2*p.lam)) →
      SeedResult G J o M W a b γ Q P.N g r := by
  intro w W Q G a b
  have c : G.Connected := (show H.1.sub.Connected from H.2).coe
  have rk : graphNullity G < g := by
    apply lt_of_le_of_lt _ rank
    unfold graphNullity
    rw [card_connectedComponent_eq_one_iff.mpr c]
    unfold G stampedRank edgeCount vertexCount
    rw [coe_edgeSet_ncard,Nat.card_coe_set_eq]; omega
  obtain ⟨mt,peak,heavy,_⟩ := physical_selected hn hc np localData H F rank M sub fuse none a b
  have l := p.hlam_lt
  norm_num at l
  have upper (i) (hi : i < 2*g) : β i < 1 ∧ β i ≤ 2*p.lam := by
    have t := (sc i hi).2.2.2.2.1
    constructor <;> linarith [p.hlam_pos]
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
  have profile : Profile G M W Q g P.N δ a b γ β := by
    intro i hi
    obtain ⟨ap,_,_,bp,_,_⟩ := sc i hi
    obtain ⟨bu,bl⟩ := upper i hi
    refine ⟨bp,bu,rfl,Real.rpow_le_rpow_of_exponent_le np.le (by linarith : -γ i ≤ β i),
      fun e he => lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le np.le bl) (heavy e he),?_⟩
    apply pull_scale (G:=D) (w:=w) (q:=fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁) _ H.1.sub
    refine ⟨fun J co ac sz => tree J co ac (sz.trans (hk i hi).2),?_⟩
    rintro ⟨C,l,n,z,t⟩
    apply safe i hi
    refine ⟨C,loop_mono le_top l,n,z,?_⟩
    rcases t with u|⟨J,c,m,r,j,f⟩
    · exact .inl u
    exact .inr ⟨asSub le_top J,⟨c.coe⟩,m,r,j,f⟩
  refine ⟨mt,?_,?_⟩
  · obtain ⟨L,s,n,len,m,ac,t⟩ := scheduled_forest c sub W (protected_peak peak) none a b 0
    exact ⟨L,n,by omega,m,ac,t,seal_plain sub mt np hd hs rk profile (by omega) s⟩
  intro I J η hu done present o r pr
  apply seed_bound c o M sub W a b np hp hd hs (transfer_seed J hp done) rk
    (hk 0 (by omega)).1 (transfer_present H J present) peak (β:=β) (lam:=p.lam)
    _ _ (fun i hi => (upper i hi).2) r pr
  · intro i hi
    obtain ⟨_,ag,bb,_,_,sz⟩ := sc i hi
    obtain ⟨bp,bu,eq,ab,_,safe⟩ := profile i hi
    exact ⟨ag,bb,bp,bu,sz,rfl,eq,ab,safe⟩
  intro e he
  refine ⟨heavy e he,?_⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact (Real.rpow_lt_rpow_of_exponent_lt np
      (by linarith [p.hnu_lt] : η < 1/3-5*p.nu)).trans_le (localData.fusion _ (fuse u v he)).2.1
theorem reduce_from_rank_and_first {K : ℕ} (hk : 10 ≤ K) {δ₀ δ : ℝ}
    (h₀ : 0 < δ₀) (hl : δ₀ < δ) (hs : δ < 1/10) (k : ℕ) :
    let r₀ := firstRank (K:=K) (by omega) δ₀ (-64)
    ∀ᶠ R : ℝ in atTop, ∀ c : ℝ, 0 < c → ∀ᶠ N : ℝ in atTop,
    ∀ {n : ℕ} {P : GroupSystem n} (_ : P.N = N) {m g : ℕ}
      {B : ExtendedBackground} {p : LocalTestParams} {A ε C d α b₀ : ℝ}
      (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (_ : P.t₀ = 0) (_ : 0 < P.t₁) (_ : 0 < A)
      (_ : PhysicalLocalConclusion P B p A ε C d)
      {D : SimpleGraph (Fin n)} (H : ConnStampedSubgraph D (Fin m))
      (F : Finset (Sym2 (Fin n))) (_ : stampedRank F H.1 < g)
      (M : SimpleGraph H.1.sub.verts) (_ : M ≤ H.1.sub.coe)
      (_ : ∀ u v, M.Adj u v → s(u.val,v.val) ∈ F)
      (_ : ∀ e ∈ F, (labels hn hc e).initialScale ≤ P.N^(-(1/3:ℝ)+p.nu))
      (_ : 0 < α) (γ β : ℕ → ℝ) (_ : ∀ i, i < 2*g → 0 < γ i ∧ γ i < α ∧ b₀ ≤ β i ∧
        0 < β i ∧ β i < p.lam/10 ∧ size g (β i) ≤ k)
      {L : ℝ} (_ : 0 < L) (wl : Sym2 (Fin n) → Fin m → ℝ)
      (_ : ∀ e l, 0 ≤ wl e l)
      (_ : ∀ e, ∑ l, wl e l = mass B.T B.Tbar A (labels hn hc e))
      (_ : ∀ j ≤ r₀, rankSum F (weightP (G:=D) L c R (Real.log P.N)
        (fun e => mass B.T B.Tbar A (labels hn hc e)) wl) j ≤ P.N ^ rankThreshold K δ₀ j)
      (_ : ∀ i, i < 2*g → ∀ s ∈ Ico 0 P.t₁, ¬ Test (· ≤ ·) ⊤
        (fun e => edgeQ (labels hn hc e) B.T B.Tbar A s)
        (fun e => prefixW (labels hn hc e) B.T B.Tbar A s)
        (size g (β i)) (P.N^(-γ i)) (P.N^(β i)) (P.N^(-(2*γ i)))),
    let w := fun e => mass B.T B.Tbar A (labels hn hc e)
    let W := w ∘ embedEdge H.1.sub
    let Q := (fun e => edgeQ (labels hn hc e) B.T B.Tbar A P.t₁) ∘ embedEdge H.1.sub
    let G := H.1.sub.coe
    let a := fun i => P.N^(-γ i)
    let b := fun i => P.N^(β i)
    Matching M ∧
    (∃ L : List (Sym2 H.1.sub.verts), L.Nodup ∧ L.length < 2*g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree ∧ ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
        Sealed G M W Q P.N a b γ 0 L z) ∧
    ∀ (I : D.Subgraph) (J : G.Subgraph) (η : ℝ), η < 1/100 →
      Ended P.N η α b₀ w g k I (J.map H.1.sub.hom) →
      (∀ e ∈ cyclicEdgesOutside (J.map H.1.sub.hom) H, P.N^(-(4*α)) ≤ w e) →
      ∀ (o : J.verts) (r : Option (Sym2 J.verts)),
      (∀ e, r = some e → e ∈ cyclic J.coe ∧ W (embedEdge J e) ≤ P.N^(2*p.lam)) →
      SeedResult G J o M W a b γ Q P.N g r := by
  intro r₀
  filter_upwards [small_tree29 hk h₀ (hl.trans hs) hl k] with R tree
  intro c cp
  filter_upwards [tree c cp,eventually_ge_atTop (3:ℝ)] with N small big
  intro n P eq m g B p A ε C d α b₀ hn hc zero pos ha data D H F rank M sub chosen fuse
    hp γ β sc L hL wl nn sum control first
  subst N
  apply proposition_2_11_reduce hn hc (by linarith) data H F rank M sub
    (fun u v h => fuse _ (chosen u v h)) (h₀.trans hl) hs hp γ β sc
  · exact small F hL _ (fun _ => measureReal_nonneg) wl nn sum control
  intro i hi
  exact physical_first_safe (labels hn hc) zero (B.hTbar.trans_le B.hTbar_le) B.hTbar ha big pos
    (first i hi)
end Blocks
end
end CoulombR3.Section2.Reduction

