import NewtonI.Outside.Support

open MeasureTheory Set Filter Function
open scoped ENNReal Topology RealInnerProductSpace
open CoulombR3.Section1
namespace NewtonI.Outside
noncomputable section
set_option maxHeartbeats 950000

open SimpleGraph CoulombR3.Section2 CoulombR3.Section3 CoulombR3.Section3.Exterior
open scoped Classical Sym2
set_option maxRecDepth 3600
variable {V : Type} [Fintype V] {i j v : V} {e f : Sym2 V} {n m l d : ℕ}
variable {s t L Y : ℝ} {k : Kernel V} {X Z : Signal V}

open Words
variable {B Reg : Set (Sym2 V)} {W : FullWalk V n} {E : Edges V l}
variable {r : Rules V} {R M : ℕ} {H : (⊤ : SimpleGraph V).Subgraph}

namespace Scheme
variable (A : Scheme V) {ret : Bool} {z : ℝ≥0∞}

def lists (H : Support V) (R m l : ℕ) :=
  letters (Words.support (realPart H A.B))
    (fun E => Allowed (realPart H A.B) H A.r.reg A.B R A.r.M E)
    (enough (realPart H A.B) A.r.reg m) l

def unitPrice (H : Support V) (R m : ℕ) (k : Kernel V) (s : ℝ) : Bill V :=
  fun l E => if E ∈ A.lists H R m l then
    A.gain^(2*R+A.r.M) * edgeWordWeight k s E else 0

def penalty (ret : Bool) (H : Support V) := if A.limited ret H then 0 else A.r.M
def feeFor (ret : Bool) (R : ℕ) (k : Kernel V) (s : ℝ) (y : ℝ≥0∞) (H : Support V) : Bill V :=
  fun l E => y * A.unitPrice H R (A.penalty ret H) k s l E +
    if A.limited ret H then 0 else A.unitPrice H R (A.minimum ret H) k s l E
def quote (ret : Bool) (R : ℕ) (k : Kernel V) (s : ℝ) (y : ℝ≥0∞) : Bill V :=
  fun l E => ∑ H ∈ A.takes ret R, A.feeFor ret R k s y H l E

variable {W : FullWalk V (n+1)} {E : Edges V (l+1)}
lemma charge (h : A.Valid) (p : A.Path ret E W z) (f : A.fits ret E W R)
    (k : Kernel V) (s : ℝ) (hr : m ≤ count A.r.reg E) :
    z * edgeWordWeight k s E ≤ A.unitPrice W.support R m k s _ E := by
  have ht := A.take p f
  have hv := p.trace.shape (Nat.succ_pos _) h.disjoint (arriving p.inbound)
    (h.matching W.support p.clear)
    (fun e he hb hd => h.marked e hb hd (Set.disjoint_right.mp p.clear he))
    (A.take_rank h ht) f.2.1
  unfold unitPrice
  rw [ite_eq_left (show E ∈ A.lists W.support R m _ from p.trace.word hv hr),p.price]
  exact mul_le_mul_left (pow_le_pow_right₀ h.gain (binary_count hv)) _

lemma last_gain (h : A.Valid) (p : A.Path ret E W z) (hi : W.verts 0 ∈ A.r.H.verts) :
    A.minimum ret W.support ≤ count A.r.reg E := by
  rw [minimum]
  split
  next hm =>
    have hf : First A.r W := (p.origin hm.1).1
    have hu := retrace A.r W hf hi (by simpa [jump] using hm.2) h.regular
    exact (some_repeat hu).trans_eq (p.trace.repeat_plain h.disjoint)
  exact Nat.zero_le _

lemma penalty_le (p : A.Path ret E W z) (h : ¬ A.live ret E W) :
    A.penalty ret W.support ≤ count A.r.reg E := by
  rw [penalty]
  split
  · exact Nat.zero_le _
  next no =>
    unfold live at h
    rw [limited,nreal,p.trace.covers] at no
    exact le_of_not_gt fun hc => h ⟨lt_of_not_ge (fun hn => no (.inl hn)),hc,fun hh => no (.inr hh)⟩

end Scheme

end
end NewtonI.Outside
