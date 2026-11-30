import Paper7.GlobalParityHamiltonianOrder
import Paper7.AlgebraPermissionDiagonalOrder

/-! A directed unweighted graph. Every occurrence has two ends and its
own middle vertex. Ascending clause edges may skip any number of false
literals; a connector cannot skip a whole clause. -/
namespace Paper7.GlobalParityHamiltonianGraph
open Equiv Equiv.Perm
structure Table (n m h:ℕ) where
  owner:Fin h→Fin n
  row:Fin h→Fin m
  sign:Fin h→Bool
abbrev Vertex (n m h:ℕ):=Fin (n+m+3) ⊕ (Fin h×Fin 3)
def port (e:Fin h) (j:Fin 3):Vertex n m h:=.inr (e,j)
def mark (c:Fin (n+m+3)):Vertex n m h:=.inl c
namespace Table
variable {n m h:ℕ} (T:Table n m h)
def lane (p q:Fin h):Prop:=T.owner p=T.owner q ∧ T.sign p=T.sign q
def first_ (p:Fin h):Prop:=∀q,T.lane p q→p≤q
def last_ (p:Fin h):Prop:=∀q,T.lane p q→q≤p
def next_ (p q:Fin h):Prop:=T.lane p q ∧ p<q ∧ ∀r,T.lane p r→p<r→q≤r
def arc (x y:Vertex n m h):Prop:=match x,y with
  | .inl i,.inl j=>n+m ≤ i.val ∧ ((j.val=i.val+1) ∨ (i.val=n+m+2 ∧ j.val=0))
  | .inl i,.inr (p,d)=>(d=0 ∧ i.val=(T.owner p).val ∧ T.first_ p) ∨ (d=2 ∧ i.val=n+(T.row p).val)
  | .inr (p,d),.inl j=>(d=2 ∧ j.val=(T.owner p).val+1 ∧ T.last_ p) ∨ (d=0 ∧ j.val=n+(T.row p).val+1)
  | .inr (p,d),.inr (q,e)=>(p=q ∧ (d.val+1=e.val ∨ e.val+1=d.val)) ∨ (d=2 ∧ e=0 ∧ T.next_ p q) ∨ (d=0 ∧ e=2 ∧ T.row p=T.row q ∧ p<q)
instance decArc (x y:Vertex n m h):Decidable (T.arc x y):=by
  rcases x with i|⟨p,d⟩ <;>rcases y with j|⟨q,e⟩ <;>unfold arc <;>unfold first_ last_ next_ lane <;>infer_instance
def graph (x y:Vertex n m h):Bool:=decide (T.arc x y)
theorem size:2<Fintype.card (Vertex n m h):=by simp [Vertex];omega
theorem middle_out (p:Fin h) (y:Vertex n m h) (edge:T.arc (port p 1) y):y=port p 0 ∨ y=port p 2:=by
  rcases y with j|⟨q,e⟩
  · simp [port,arc] at edge
  · change (p=q ∧ (1+1=e.val ∨ e.val+1=1)) ∨ _ ∨ _ at edge
    rcases edge with ⟨rfl,d⟩|⟨bad,_⟩|⟨bad,_⟩
    · fin_cases e <;> simp_all [port]
    · exact False.elim ((by decide:(1:Fin 3)≠2) bad)
    · exact False.elim ((by decide:(1:Fin 3)≠0) bad)
theorem middle_in (p:Fin h) (y:Vertex n m h) (edge:T.arc y (port p 1)):y=port p 0 ∨ y=port p 2:=by
  rcases y with j|⟨q,e⟩
  · simp [port,arc] at edge
  · change (q=p ∧ (e.val+1=1 ∨ 1+1=e.val)) ∨ _ ∨ _ at edge
    rcases edge with ⟨rfl,d⟩|⟨_,bad,_⟩|⟨_,bad,_⟩
    · fin_cases e <;> simp_all [port]
    · exact False.elim ((by decide:(1:Fin 3)≠0) bad)
    · exact False.elim ((by decide:(1:Fin 3)≠2) bad)
def orientation (f:Perm (Vertex n m h)) (p:Fin h):Bool:=decide (f (port p 0)=port p 1)
theorem oriented (f:Perm (Vertex n m h)) (cycle:f.IsCycleOn Set.univ) (edges:∀x,T.arc x (f x)) (p:Fin h):
    if orientation f p then (f (port p 0)=port p 1 ∧ f (port p 1)=port p 2)
    else (f (port p 2)=port p 1 ∧ f (port p 1)=port p 0):=by
  have enter:=edges (f.symm (port p 1));rw [Equiv.apply_symm_apply] at enter
  rcases GlobalParityHamiltonianOrder.triplet f cycle size _ _ _ (T.middle_in p _ enter) (T.middle_out p _ (edges _)) with front|back
  · simpa only [orientation,front.1,decide_true,if_true] using front
  · have bad:f (port p 0)≠port p 1:=by intro eq;have :=f.injective (eq.trans back.1.symm);simp [port] at this
    simpa only [orientation,decide_eq_false bad,Bool.false_eq_true,if_false] using back
end Table
#print axioms Table.oriented
end Paper7.GlobalParityHamiltonianGraph

