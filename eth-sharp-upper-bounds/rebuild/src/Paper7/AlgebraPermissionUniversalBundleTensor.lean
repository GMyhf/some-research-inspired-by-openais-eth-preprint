import Paper7.AlgebraPermissionUniversalWired
import Paper7.AlgebraPermissionUniversalOddBundle

/-! The exact incidence map of a single augmented bundle. On its old
ports this is the product of ordinary two-input equality rows,
negative unit clauses, and the original mixed-sign binary clause. -/
namespace Paper7.PermissionUniversalBundleTensor
open Finset PermissionUniversalAux PermissionUniversalChain PermissionUniversalWired
  PermissionUniversalOddBundle PermissionUniversalPath
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
abbrev Ports (n:ℕ):=Inc n×Bool→Bool
abbrev Wires (n:ℕ):=Target n×Bool→Bool

def pieces (c:ℕ):Links (2*c)×Spare c≃Wires (2*c) where
  toFun q e:=e.1.elim (fun j=>q.1 (j,e.2)) (fun i=>q.2 (i,e.2))
  invFun z:=(fun i=>z (.inl i.1,i.2),fun i=>z (.inr i.1,i.2))
  left_inv q:=rfl
  right_inv z:=funext fun e=>by rcases e with ⟨j|i,b⟩ <;> rfl

def onOld (n:ℕ) (z:Wires n):Ports n:=fun q=>z ((matchPort n).symm q)
def boundary (n:ℕ) (z:Ports n):Bool×Bool:=(z (none,false),z (none,true))
def equalities (n:ℕ) (z:Ports n):Prop:=∀i:Fin n,z (some (i,false),false)=z (some (i,true),false)
def markedPair (c:ℕ) (z:Ports (2*c)) (j:Fin c):Quad:=
  ((z (some (pair c (j,false),false),true),z (some (pair c (j,false),true),true)),
    (z (some (pair c (j,true),true),true),z (some (pair c (j,true),false),true)))
noncomputable def oldRows (c:ℕ) (z:Ports (2*c)):ℤ:=
  (if equalities (2*c) z then 1 else 0)*
    ∏j:Fin c,pin (markedPair c z j).1.1*binary (markedPair c z j).1.2 (markedPair c z j).2.1*pin (markedPair c z j).2.2

theorem matched (c:ℕ) (x:Links (2*c)) (y:Spare c):
    (boundary (2*c) (onOld (2*c) (pieces c (x,y)))=(x (0,false),x (Fin.last (2*c),true))) ∧
    (equalities (2*c) (onOld (2*c) (pieces c (x,y))) ↔ Stitched x) ∧
    ∀j:Fin c,markedPair c (onOld (2*c) (pieces c (x,y))) j=load c y j:=by
  refine ⟨rfl,Iff.rfl,?_⟩
  intro j
  simp [markedPair,onOld,pieces,matchPort,index,parity,load]

theorem ordinary (c:ℕ) (x:Links (2*c)) (y:Spare c):
    oldRows c (onOld (2*c) (pieces c (x,y)))=(if Stitched x then 1 else 0)*clauses c y:=by
  rw [oldRows,if_congr (matched c x y).2.1 rfl rfl]
  simp only [(matched c x y).2.2,clauses]

noncomputable def localValue (c:ℕ) (z:Wires (2*c)):ℤ:=
  oldRows c (onOld (2*c) z)*∏j:Target (2*c),mat (z (j,false)) (z (j,true))

theorem response (c:ℕ) (b:Bool×Bool→ℤ):
    (∑z:Wires (2*c),b (boundary (2*c) (onOld (2*c) z))*localValue c z)=
    19^c*(∑u:Bool×Bool,b u*(mat^(2*c+1)) u.1 u.2):=by
  rw [←(pieces c).sum_comp,Fintype.sum_prod_type]
  let score (x:Links (2*c)):ℤ:=if Stitched x then b (x (0,false),x (Fin.last (2*c),true))*
      ∏j:Fin (2*c+1),mat (x (j,false)) (x (j,true)) else 0
  calc
    _=∑x:Links (2*c),∑y:Spare c,score x*(clauses c y*edges c y):=by
      apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
      rw [(matched c x y).1,localValue,ordinary,Fintype.prod_sum_type]
      change _*((_*_)*((∏j:Fin (2*c+1),mat (x (j,false)) (x (j,true)))*edges c y))=_
      unfold score;split_ifs <;> ring
    _=(∑x:Links (2*c),score x)*(∑y:Spare c,clauses c y*edges c y):=by rw [sum_mul];simp_rw [mul_sum]
    _=_:=by rw [PermissionUniversalOddBundle.exact];unfold score;rw [PermissionUniversalWired.contract,mul_comm]

#print axioms matched
#print axioms response
end Paper7.PermissionUniversalBundleTensor
