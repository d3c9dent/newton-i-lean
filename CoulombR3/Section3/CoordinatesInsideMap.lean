import CoulombR3.Section3.CoordinatesPlain
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.Coordinates
open Section1 Section2 Section2.Particles Diagonal Orbit
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {a : ℝ}


open SimpleGraph Reduction.Blocks Layout
namespace Replay
variable {V : Set (Fin n)} {M : SimpleGraph V} {L : Layout V}
  {W : Type} [Fintype W] {D R : SimpleGraph W} {f : W → V} {d : V → ℕ}
  {o : Option R.ConnectedComponent} {S J B : Finset (Live D R)} {e g : Live D R}
  {v w : R.ConnectedComponent} {x y : W}
attribute [local instance high] liveEq

open Sync
variable {i j g₀ k : ℕ} {N δ : ℝ} {a₀ b₀ α β : ℕ → ℝ} {μ : Sym2 W → ℝ}
    {q : Sym2 W → ℝ → ℝ} {C : Finset (Sym2 W)} {T : Finset (Live D R)}
    {D' F' : SimpleGraph W} {Z : Finset (Sym2 V)}

variable {rate : Rates V} {z : W → W} {A : List (Sym2 W)}

variable {U : SimpleGraph W}

lemma Export.smaller (h : Export D U f μ q N α k rate) (m : D' ≤ D) :
    Export D' U f μ q N α k rate :=
  ⟨h.mass,fun i e C he l => h.chord i e C he (loop_mono m l)⟩

lemma Export.restrict {G : SimpleGraph V} (J : G.Subgraph) {F₀ : SimpleGraph V}
    {U₀ : SimpleGraph J.verts} {w₀ : Sym2 V → ℝ} {q₀ : Sym2 V → ℝ → ℝ}
    (h : Export G F₀ id w₀ q₀ N α k rate)
    (inc : ∀ f ∈ U₀.edgeSet, embedEdge J f ∈ F₀.edgeSet) :
    Export J.coe U₀ Subtype.val (w₀ ∘ embedEdge J) (q₀ ∘ embedEdge J) N α k rate := by
  refine ⟨fun e => by simpa [embedEdge] using h.mass (embedEdge J e),?_⟩
  intro i e C he l pay path span size
  let _ : DecidableEq V := fun a b => Classical.propDecidable (a = b)
  have h₀ := h.chord i (embedEdge J e) (C.image (embedEdge J))
    (Finset.mem_image_of_mem _ he) (loop_embed l) pay
  rw [Sym2.map_id] at h₀
  apply h₀
  · intro f m ne
    obtain ⟨g,t,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨p,b⟩ := path g t (fun eq => ne (congrArg _ eq))
    exact ⟨inc g p,b⟩
  · rw [embed_span q₀ C ⟨e,he⟩]
    exact span
  exact Finset.card_image_le.trans size

lemma restrict_limits (u : Limits D R μ q N δ g₀ k a₀ b₀ α β)
    (H : D.Subgraph) (c : H.Connected) (sub : R.comap (Subtype.val : H.verts → W) ≤ H.coe) :
    Limits H.coe (R.comap Subtype.val) (μ ∘ embedEdge H) (q ∘ embedEdge H)
      N δ g₀ k a₀ b₀ α β := by
  refine ⟨u.hn,u.hd,u.hs,sub,?_,(embed_rank c).trans_lt ((rank_mono H.spanningCoe_le).trans_lt u.rank),
    u.cap,?_⟩
  · intro x y z a b
    exact Subtype.ext (u.mt _ _ _ a b)
  intro i hi
  obtain ⟨a,b,h,d,f,s⟩ := u.prof i hi
  refine ⟨a,b,h,d,?_,pull_scale s H⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => exact f s(x.val,y.val) he

omit [Fintype W] in
lemma RowMap.head (e : Sym2 W) (u : RowMap L D R f (e::A) z) :
    RowMap L (D.deleteEdges {e}) R f A z := by
  have eq : (D.deleteEdges {e}).deleteEdges {g | g ∈ A} =
      D.deleteEdges {g | g ∈ e::A} := by ext; simp
  refine ⟨?_,u.skip.sub (fun _ h => List.mem_cons_of_mem _ h),?_⟩
  · intro x p m
    obtain ⟨y,rfl,h⟩ := u.parent _ _ m
    exact ⟨y,rfl,(deleteEdges_adj ..).mpr ⟨h,fun q => u.skip y x
      (List.mem_cons.mpr (.inl q)) m⟩⟩
  rw [eq]
  exact u.read

end Replay

end
end CoulombR3.Section3.Coordinates
