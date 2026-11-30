import MainClonedCNF
import Paper7.AlgebraNativeNetwork

/-! The literal-occurrence graph of the unabridged four-clone CNF.
Each literal becomes one subdivision equality row and contributes both
of its physical wires. The variable columns keep all clone occurrences,
and the clause columns keep unary, edge and cyclic implication clauses. -/
noncomputable section
namespace Paper7.FourCloneMoment.CNF
open MainClonedCNF NativeNetwork
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (regular:∀v,GraphCutMoments.degree G v=3)
abbrev Literal:=Port G
abbrev Wire:=Literal G×Bool
abbrev Clause:=V⊕(G⊕(V×Fin 4))
abbrev Column:=(V×Fin 4)⊕Clause G
abbrev pin (v:V):Literal G:=Sum.inl v
abbrev pair_ (e:G) (right:Bool):Literal G:=Sum.inr (Sum.inl (e,right))
abbrev cycle_ (v:V) (k:Fin 4) (end_:Bool):Literal G:=Sum.inr (Sum.inr (v,k,end_))
def cloneId : Literal G→V×Fin 4
  | .inl v=>(v,0)
  | .inr (.inl (e,false))=>(e.1.1,leftSlot G regular e)
  | .inr (.inl (e,true))=>(e.1.2,rightSlot G regular e)
  | .inr (.inr (v,k,false))=>(v,k)
  | .inr (.inr (v,k,true))=>(v,k+1)
def clauseId : Literal G→Clause G
  | .inl v=>.inl v
  | .inr (.inl (e,_))=>.inr (.inl e)
  | .inr (.inr (v,k,_))=>.inr (.inr (v,k))
def owner (i:Wire G):Column G:=if i.2 then .inr (clauseId G i.1) else .inl (cloneId G regular i.1)
def representative (v:V×Fin 4):Literal G:=cycle_ G v.1 v.2 false
omit [Fintype V] in
@[simp] theorem rep_at (v:V×Fin 4):cloneId G regular (representative G v)=v:=rfl

def rowAccept (p:Literal G) (x:Wire G→Bool):Bool:=decide (x (p,false)=x (p,true))
def colAccept (σ:V→Bool) : Column G→(Wire G→Bool)→Bool
  | .inl u,x=>decide (∀i,cloneId G regular i=u→x (i,false)=x (representative G u,false))
  | .inr (.inl v),x=>decide (x (pin G v,true)=σ v)
  | .inr (.inr (.inl e)),x=>x (pair_ G e false,true)||x (pair_ G e true,true)
  | .inr (.inr (.inr (v,k))),x=>!x (cycle_ G v k false,true)||x (cycle_ G v k true,true)
def numeral {R:Type} [CommRing R] (b:Bool):R:=if b then 1 else 0

omit [Fintype V] [DecidableEq V] in
theorem row_local (p:Literal G) (x y:Wire G→Bool) (eq_:∀e:Wire G,e.1=p→x e=y e):
    rowAccept G p x=rowAccept G p y:=by unfold rowAccept;rw [eq_ (p,false) rfl,eq_ (p,true) rfl]
theorem col_local (σ:V→Bool) (v:Column G) (x y:Wire G→Bool) (eq_:∀e:Wire G,owner G regular e=v→x e=y e):
    colAccept G regular σ v x=colAccept G regular σ v y:=by
  rcases v with v|v
  · apply decide_eq_decide.mpr
    have write (i:Literal G) (h:cloneId G regular i=v):x (i,false)=y (i,false):=eq_ _ (congrArg Sum.inl h)
    have pivot:=write (representative G v) rfl
    constructor
    · intro all_ i hi;rw [←write i hi,←pivot];exact all_ i hi
    · intro all_ i hi;rw [write i hi,pivot];exact all_ i hi
  · rcases v with v|v
    · exact congrArg (fun b=>decide (b=σ v)) (eq_ (pin G v,true) rfl)
    · rcases v with e|⟨v,k⟩
      · exact congrArg₂ (·||·) (eq_ (pair_ G e false,true) rfl) (eq_ (pair_ G e true,true) rfl)
      · exact congrArg₂ (fun b c=>(!b)||c) (eq_ (cycle_ G v k false,true) rfl) (eq_ (cycle_ G v k true,true) rfl)

def network (R:Type) [CommRing R] (σ:V→Bool):Net R where
  E:=Wire G
  V:=Literal G
  W:=Column G
  eFinite:=inferInstance
  vFinite:=inferInstance
  wFinite:=inferInstance
  left:=Prod.fst
  right:=owner G regular
  lval p x:=numeral (rowAccept G p x)
  rval u x:=numeral (colAccept G regular σ u x)
  llocal p x y eq_:=congrArg numeral (row_local G p x y eq_)
  rlocal v x y eq_:=congrArg numeral (col_local G regular σ v x y eq_)

include regular in
theorem wire_count:Fintype.card (Wire G)=24*Fintype.card V:=by rw [Fintype.card_prod,Fintype.card_bool,port_card G regular];omega

def assignment (a:V×Fin 4→Bool) (e:Wire G):Bool:=a (cloneId G regular e.1)
def read (x:Wire G→Bool) (u:V×Fin 4):Bool:=x (representative G u,false)
omit [Fintype V] in
theorem read_assignment (a:V×Fin 4→Bool):read G (assignment G regular a)=a:=rfl

theorem propagated (x:Wire G→Bool) (rows:∀p,rowAccept G p x=true)
    (clones:∀u,colAccept G regular (fun _=>false) (.inl u) x=true):
    assignment G regular (read G x)=x:=by
  funext e
  obtain ⟨p,b⟩:=e
  have all_:(∀i,cloneId G regular i=cloneId G regular p→x (i,false)=x (representative G (cloneId G regular p),false)):=
    of_decide_eq_true (clones (cloneId G regular p))
  have eq: x (p,false)=x (p,true):=of_decide_eq_true (rows p)
  change x (representative G (cloneId G regular p),false)=x (p,b)
  cases b
  · exact (all_ p rfl).symm
  · exact (all_ p rfl).symm.trans eq

private theorem through_cycle (a b c d:Bool): (a=true→b=true)→(b=true→c=true)→(c=true→d=true)→(d=true→a=true)→b=a ∧ c=a ∧ d=a:=by
  revert a b c d;decide

theorem accepted (σ:V→Bool) (a:V×Fin 4→Bool):
    (∀u,colAccept G regular σ u (assignment G regular a)=true) ↔
    a=(fun u=>σ u.1) ∧ PinnedCNF.AllEdges G σ:=by
  constructor
  · intro ok
    have pinOK(v:V):a (v,0)=σ v:=of_decide_eq_true (ok (.inr (.inl v)))
    have flow(v:V) (i:Fin 4):a (v,i)=true→a (v,i+1)=true:=by
      have h:=ok (.inr (.inr (.inr (v,i))))
      change ((!a (v,i))||a (v,i+1))=true at h
      intro yes;simpa [yes] using h
    have same (v:V):∀i:Fin 4,a (v,i)=a (v,0):=by
      have pass:=through_cycle (a (v,0)) (a (v,1)) (a (v,2)) (a (v,3)) (flow v 0) (flow v 1) (flow v 2) (flow v 3)
      intro i;fin_cases i
      · rfl
      · exact pass.1
      · exact pass.2.1
      · exact pass.2.2
    have eq:a=fun u=>σ u.1:=funext (fun u=>(same u.1 u.2).trans (pinOK u.1))
    refine ⟨eq,?_⟩
    intro e he
    have h:=ok (.inr (.inr (.inl ⟨e,he⟩)))
    change (a (e.1,leftSlot G regular ⟨e,he⟩)||a (e.2,rightSlot G regular ⟨e,he⟩))=true at h
    rw [eq] at h;simpa only [Bool.or_eq_true] using h
  · rintro ⟨rfl,edges⟩ u
    rcases u with v|v
    · apply decide_eq_true;intro i hi;exact congrArg (fun a=>σ a.1) hi
    · rcases v with v|v
      · exact decide_eq_true rfl
      · rcases v with e|⟨v,k⟩
        · change (σ e.1.1||σ e.1.2)=true;simpa only [Bool.or_eq_true] using edges e.val e.property
        · change ((!σ v)||σ v)=true;cases σ v <;> rfl

end Paper7.FourCloneMoment.CNF
#print axioms Paper7.FourCloneMoment.CNF.propagated
#print axioms Paper7.FourCloneMoment.CNF.accepted
