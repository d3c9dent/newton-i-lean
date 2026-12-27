import CoulombR3.Section3.CoordinatesTime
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


open SimpleGraph Sync Exterior
variable {H : Full n} {τ : Pins.Times n} {D : Fin n → ℕ}
  {i j p : Fin n} {I : Fin n → Trip a} {W : (⊤ : SimpleGraph (Fin n)).Walk i j}
  {F : Field (Fin n) R3} {t s : ℝ} {x y z : PhasePoint}

def Pass (H : Full n) (F : Field (Fin n) R3) (I : Fin n → Trip a)
    (r : List (Fin n)) (x y : PhasePoint) :=
  ∀ R : Fin n → Op PhasePoint, (∀ i ∈ r, Transfer (I i) (cross H i) F (R i)) →
    ordered R r x = y

def Relay (H : Full n) (τ : Pins.Times n) (D : Fin n → ℕ)
    (F : Field (Fin n) R3) (a : ℝ) (i : Fin n) (t : ℝ) (x y : PhasePoint) :=
  ∃ j, ∃ W : (⊤ : SimpleGraph (Fin n)).Walk i j, ∃ I : Fin n → Trip a,
    Train H τ D W I ∧ (I i).dst = t ∧ Pass H F I W.support.tail x y

lemma Pass.replace {l : List (Fin n)} (h : Pass H F I l x y) (m : p ∉ l) (q : Trip a) :
    Pass H F (update I p q) l x y := by
  intro R hR
  apply h R
  intro j hj
  have hv := hR j hj
  rwa [update_of_ne (show j ≠ p from fun e => m (e ▸ hj))] at hv

lemma Relay.id (m : i ∈ H.verts) (ht : t ∈ Icc 0 a) (τ : Pins.Times n)
    (D : Fin n → ℕ) (F : Field (Fin n) R3) (x : PhasePoint) : Relay H τ D F a i t x x :=
  ⟨i,.nil,fun _ => ⟨t,t,ht,ht⟩,Train.single m τ D _,rfl,by intro R _; rfl⟩

def Moves (H : Full n) (F : Field (Fin n) R3) (i : Fin n) (u : Trip a) (z x : PhasePoint) :=
  ∀ R, Transfer u (cross H i) F R → R z = x

lemma Relay.use (h : Relay H τ D F a i t x y)
    (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) (m : Moves H F i ⟨s,t,hs,ht⟩ z x) :
    ∃ j, ∃ W : (⊤ : SimpleGraph (Fin n)).Walk i j, ∃ I : Fin n → Trip a,
      Train H τ D W I ∧ (I i).src = s ∧ Pass H F I W.support z y := by
  obtain ⟨j,W,I,r,rfl,p⟩ := h
  let q : Trip a := ⟨s,(I i).dst,hs,ht⟩
  refine ⟨j,W,update I i q,r.replace hs,by rw [update_self],?_⟩
  have eq : W.support = i::W.support.tail := by cases W <;> simp
  rw [eq]
  intro R hR
  have e := hR i (List.mem_cons_self ..)
  rw [update_self] at e
  rw [ordered,ContinuousLinearMap.comp_apply,m _ e]
  exact p.replace r.tail_free q R (fun l hl => hR _ (List.mem_cons_of_mem _ hl))

lemma Relay.prepend (h : Relay H τ D F a i t x y)
    (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) (m : Moves H F i ⟨s,t,hs,ht⟩ z x)
    (e : H.Adj p i) (v : D p < D i) (time : s = PinMoment.pin (τ s(p,i))) :
    Relay H τ D F a p s z y := by
  obtain ⟨j,W,I,r,src,f⟩ := h.use hs ht m
  have r' := r.prepend e v (src.trans time)
  refine ⟨_,_,_,r',?_,?_⟩
  · rw [update_self]; exact src
  rw [Walk.support_cons,List.tail_cons]
  exact f.replace (fun h => v.not_ge (r.lower p h)) _

lemma Relay.bound {C B N ε ν : ℝ} {k : Kernel (Fin n)} {joint : Sym2 (Fin n) → Prop}
    (h : Relay H τ D F a i t x y)
    (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) (m : Moves H F i ⟨s,t,hs,ht⟩ z x)
    (tr : Pins.Tracks H B τ C) (ab : a ≤ B)
    (q : Propagation H a ((C+2)*B) N ε ν k joint)
    (raw : ∀ J, Raw k a J F) :
    ‖y‖ ≤ N^(6*ε)*‖z‖ := by
  obtain ⟨j,W,I,r,_,f⟩ := h.use hs ht m
  obtain ⟨⟨R,u⟩,b⟩ := q.paths r.simple r.inside I (r.length_le tr ab)
    (fun _ => F) (fun _ _ => raw _)
  rw [← f R u]
  exact (ordered R W.support).le_of_opNorm_le (b R u).2 z

end
end CoulombR3.Section3.Coordinates
