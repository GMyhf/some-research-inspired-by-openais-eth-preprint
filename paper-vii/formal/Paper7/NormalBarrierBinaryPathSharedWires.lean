import Paper7.NormalBarrierBinaryPathSource
import Mathlib.Data.Finset.Sort
/-! Multiple named outlets may refer to the same old wire. In increasing
witness order, subdivide that wire once per requested outlet. The new
segments are distinct and every new vertex has exactly two incident bits. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Shared
open Fingerprint StatePath BitPath
open scoped Classical BigOperators
variable {E S:Type} {w:ℕ} (H:Host E S w)
def family (e:E):Finset (Fin w):=Finset.univ.filter (fun i=>H.wire i=e)
def count (e:E):=(family H e).card
def order (e:E):Fin (count H e)≃{i//H.wire i=e}:=
  ((family H e).orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (by intro i;simp [family]))
def index (i:Fin w):Fin (count H (H.wire i)):=(order H _).symm ⟨i,rfl⟩
abbrev Seg:=Σe:E,Fin (count H e+1)
abbrev Joint:=Σe:E,Fin (count H e)
abbrev Sites:=S⊕Joint H
def joints:Joint H≃Fin w:=(Equiv.sigmaCongrRight (order H)).trans (Equiv.sigmaFiberEquiv H.wire)
def chosen (i:Fin w):Seg H:=⟨H.wire i,(index H i).castSucc⟩
def first (e:E):Seg H:=⟨e,0⟩
def last (e:E):Seg H:=⟨e,Fin.last _⟩
def before (j:Joint H):Seg H:=⟨j.1,j.2.castSucc⟩
def after (j:Joint H):Seg H:=⟨j.1,j.2.succ⟩
def ends (p:Seg H):Bool→Sites H
  | false=>if h:0<p.2.val then .inr ⟨p.1,⟨p.2.val-1,by have:=p.2.isLt;omega⟩⟩ else .inl (H.endpt p.1 false)
  | true=>if h:p.2.val<count H p.1 then .inr ⟨p.1,⟨p.2.val,h⟩⟩ else .inl (H.endpt p.1 true)
@[simp] theorem ends_first (e:E):ends H (first H e) false=.inl (H.endpt e false):=by simp [ends,first]
@[simp] theorem ends_last (e:E):ends H (last H e) true=.inl (H.endpt e true):=by simp [ends,last]
@[simp] theorem before_right (j:Joint H):ends H (before H j) true=.inr j:=by
  rcases j with ⟨e,j⟩;simp [ends,before,j.isLt]
@[simp] theorem after_left (j:Joint H):ends H (after H j) false=.inr j:=by
  rcases j with ⟨e,j⟩;simp [ends,after]
def project (p:Seg H→Bool) (e:E):=p (first H e)
def constant (p:E→Bool) (s:Seg H):=p s.1
def agree (p:Seg H→Bool):Prop:=∀j:Joint H,p (before H j)=p (after H j)
theorem constant_project (p:Seg H→Bool) (valid:agree H p):constant H (project H p)=p:=by
  funext s;rcases s with ⟨e,j⟩
  refine Fin.induction ?_ (fun i ih=>?_) j
  · rfl
  · exact ih.trans (valid ⟨e,i⟩)
theorem agree_constant (p:E→Bool):agree H (constant H p):=fun _=>rfl
def leftInput (s:S) (ps:Local (ends H) (.inl s)):Local H.endpt s:=
  fun e side h=>match side,h with
  | false,h=>ps (first H e) false ((ends_first H e).trans (congrArg Sum.inl h))
  | true,h=>ps (last H e) true ((ends_last H e).trans (congrArg Sum.inl h))
def newTable: (s:Sites H)→Local (ends H) s→Bool
  | .inl s,ps=>H.table s (leftInput H s ps)
  | .inr j,ps=>decide (ps (before H j) true (before_right H j)=ps (after H j) false (after_left H j))
def host:Host (Seg H) (Sites H) w where
  endpt:=ends H
  table:=newTable H
  wire:=chosen H
  side:=fun _=>true
theorem physical_choice (i:Fin w):joints H ⟨H.wire i,index H i⟩=i:=by
  change ((order H (H.wire i)) ((order H (H.wire i)).symm ⟨i,rfl⟩)).val=i
  rw [Equiv.apply_symm_apply]
theorem chosen_injective:Function.Injective (host H).wire:=by
  intro i j h
  have f:Function.Injective (before H):=by
    rintro ⟨e,i⟩ ⟨d,j⟩ eq_
    have he:e=d:=congrArg Sigma.fst eq_
    subst d
    obtain v:=Sigma.mk.inj_iff.mp eq_
    exact Sigma.ext rfl (heq_of_eq (Fin.castSucc_injective _ (eq_of_heq v.2)))
  have same:=f (a₁:=⟨H.wire i,index H i⟩) (a₂:=⟨H.wire j,index H j⟩) h
  exact (physical_choice H i).symm.trans ((congrArg (joints H) same).trans (physical_choice H j))
theorem values (p:E→Bool) (s:S):
    leftInput H s (localBit (ends H) (constant H p) (.inl s))=localBit H.endpt p s:=by
  funext e side h;cases side <;>rfl
theorem good_constant (p:E→Bool):good (host H) (constant H p)↔good H p:=by
  constructor
  · intro h s;have t:=h (.inl s)
    change H.table s (leftInput H s (localBit (ends H) (constant H p) (.inl s)))=true at t
    rwa [values] at t
  · intro h s;cases s with
    | inl s=>change H.table s (leftInput H s (localBit (ends H) (constant H p) (.inl s)))=true;rw [values];exact h s
    | inr j=>change decide (_=_)=true;exact decide_eq_true rfl
theorem good_agrees (p:Seg H→Bool) (h:good (host H) p):agree H p:=by
  intro j;exact of_decide_eq_true (h (.inr j))
theorem same_label (p:E→Bool):label (host H) (constant H p)=label H p:=rfl
theorem cards [Fintype E]:Fintype.card (Seg H)=Fintype.card E+w ∧ Fintype.card (Joint H)=w:=by
  have joint:Fintype.card (Joint H)=w:=(Fintype.card_congr (joints H)).trans (Fintype.card_fin _)
  have sum:∑e:E,count H e=w:=by simpa only [Joint,Fintype.card_sigma,Fintype.card_fin] using joint
  refine ⟨?_,joint⟩
  simp only [Seg,Fintype.card_sigma,Fintype.card_fin,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,mul_one,sum,Nat.add_comm]

end Paper7.NormalBarrier.BinaryPath.Shared
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.chosen_injective
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.good_constant
