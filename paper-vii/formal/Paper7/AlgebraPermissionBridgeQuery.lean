import Paper7.AlgebraPermissionBridgeCoverage

/-! One ordinary numbered directed endpoint-path query represents all
unknown components. Gluing two queries creates exactly one forward arc
and never asks either query while selecting a candidate. -/
namespace Paper7.PermissionBridgeQuery
open Finset PermissionBridgeReach PermissionBridgeSplit PermissionPathRelabel PermissionBridgeOrder

structure Query where
  n:ℕ
  graph:Graph (Fin n)
  start:Fin n
  last:Fin n

def value (Q:Query):ℕ:=(PermissionBridgeBrute.paths Q.graph Q.start Q.last).card

theorem value_spec (Q:Query):value Q=Nat.card (Paths Q.graph Q.start Q.last):=PermissionBridgeBrute.path_count ..

def numbers (V:Type) [Fintype V] [LinearOrder V] : Fin (Fintype.card V)≃V:=
  ((univ:Finset V).orderIsoOfFin (card_univ)).toEquiv.trans (Equiv.subtypeUnivEquiv mem_univ)

def encode {V:Type} [Fintype V] [LinearOrder V](G:Graph V)(a d:V):Query:=
  let e:=numbers V
  ⟨Fintype.card V,fun x y=>G (e x) (e y),e.symm a,e.symm d⟩

theorem encode_value {V:Type} [Fintype V] [LinearOrder V](G:Graph V)(a d:V):value (encode G a d)=Nat.card (Paths G a d):=by
  rw [value_spec]
  let e:=(numbers V).symm
  let q:=PermissionPathRelabel.equiv (G:=fun x y=>G x y=true) (H:=fun x y=>G (numbers V x) (numbers V y)=true) e a d (fun x y=>by simp [e])
  exact (Nat.card_congr q).symm

def connect (P Q:Query):Graph (Fin P.n⊕Fin Q.n)
  | .inl x,.inl y=>P.graph x y
  | .inl x,.inr y=>decide (x=P.last ∧ y=Q.start)
  | .inr _,.inl _=>false
  | .inr x,.inr y=>Q.graph x y

def append (P Q:Query):Query:=
  let e:=finSumFinEquiv (m:=P.n) (n:=Q.n)
  ⟨P.n+Q.n,fun x y=>connect P Q (e.symm x) (e.symm y),e (.inl P.start),e (.inr Q.last)⟩

theorem append_value (P Q:Query):value (append P Q)=value P*value Q:=by
  simp only [value_spec]
  let e:=finSumFinEquiv (m:=P.n) (n:=Q.n)
  let L(x y:Fin P.n):=P.graph x y=true
  let H(x y:Fin Q.n):=Q.graph x y=true
  have local_(x y:Fin P.n⊕Fin Q.n):chain L H P.last Q.start x y↔ connect P Q x y=true:=by
    cases x <;> cases y <;> simp [chain,connect,L,H]
  let rel:=PermissionPathRelabel.equiv (G:=chain L H P.last Q.start)
    (H:=fun x y=>connect P Q (e.symm x) (e.symm y)=true) e (.inl P.start) (.inr Q.last)
    (fun x y=>by simpa only [Equiv.symm_apply_apply] using local_ x y)
  exact (Nat.card_congr ((PermissionBridgeProduct.equiv L H P.start P.last Q.start Q.last).trans rel)).symm.trans (Nat.card_prod _ _)

structure Plan where
  factor:ℕ
  request:Option Query

def arity (p:Plan):ℕ:=p.request.elim 0 Query.n
def answer (p:Plan)(oracle:Query→ℕ):ℕ:=p.factor*p.request.elim 1 oracle

def known (C:ℕ):Plan:=⟨C,none⟩
def ask (q:Query):Plan:=⟨1,some q⟩
def merge (p q:Plan):Plan:=⟨p.factor*q.factor,match p.request,q.request with
  | none,r=>r | r,none=>r | some P,some Q=>some (append P Q)⟩

theorem merge_arity (p q:Plan):arity (merge p q)=arity p+arity q:=by
  rcases p with ⟨f,_|P⟩ <;> rcases q with ⟨g,_|Q⟩ <;> simp [arity,merge,append]

theorem merge_answer (p q:Plan):answer (merge p q) value=answer p value*answer q value:=by
  rcases p with ⟨f,_|P⟩ <;> rcases q with ⟨g,_|Q⟩ <;> simp [answer,merge,append_value] <;> ring

#print axioms encode_value
#print axioms append_value
#print axioms merge_answer
end Paper7.PermissionBridgeQuery
