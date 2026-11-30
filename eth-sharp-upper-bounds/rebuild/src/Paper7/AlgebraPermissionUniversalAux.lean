import Paper7.AlgebraPermissionUniversalPath
import Paper7.AlgebraPermissionUniversalStrand
import Paper7.DefinitionalCNF
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual three auxiliary clauses, their unique extension,
and the complete old-port matching in one odd-length path bundle. -/
namespace Paper7.PermissionUniversalAux
open Finset DefinitionalCNF
open scoped BigOperators

def gadget:CNF Bool:=[[(false,false)],[(false,true),(true,false)],[(true,false)]]

theorem unique (z:Bool→Bool):Holds gadget z ↔ z false=false ∧ z true=false:=by
  simp [Holds,gadget,clauseValue,literalValue];cases z false <;> cases z true <;> decide

def binary (i j:Bool):ℤ:=if clauseValue (fun s=>if s then j else i) gadget[1] then 1 else 0
def pin (i:Bool):ℤ:=if clauseValue (fun _=>i) gadget[0] then 1 else 0

theorem odd_value:(∑a:Bool,∑u:Bool,∑v:Bool,∑b:Bool,
    pin a*PermissionUniversalPath.mat a u*binary u v*PermissionUniversalPath.mat v b*pin b)=19:=by
  simp [pin,binary,gadget,clauseValue,literalValue,PermissionUniversalPath.entries]

abbrev Inc (n:ℕ):=Option (Fin n×Bool)
abbrev Target (n:ℕ):=Fin (n+1)⊕Fin n

def literal (i:Fin n):Bool:=decide (i.val%2=1)

def ends (n:ℕ):Target n×Bool→Inc n×Bool
  | (.inl j,false)=>match finSuccEquiv n j with
    | none=>(none,false)
    | some i=>(some (i,true),false)
  | (.inl j,true)=>match finSuccEquivLast j with
    | none=>(none,true)
    | some i=>(some (i,false),false)
  | (.inr i,s)=>(some (i,if s then !(literal i) else literal i),true)

def index (n:ℕ):Inc n×Bool→Target n×Bool
  | (none,false)=>(.inl 0,false)
  | (none,true)=>(.inl (Fin.last n),true)
  | (some (i,s),false)=>if s then (.inl i.succ,false) else (.inl i.castSucc,true)
  | (some (i,s),true)=>(.inr i,decide (s≠literal i))

def matchPort (n:ℕ):Target n×Bool≃Inc n×Bool where
  toFun:=ends n
  invFun:=index n
  left_inv q:=by
    rcases q with ⟨j|i,s⟩ <;> cases s
    · cases h:finSuccEquiv n j with
      | none=>rw [finSuccEquiv_eq_none.mp h];rfl
      | some i=>have eq:j=i.succ:=(finSuccEquiv n).apply_eq_iff_eq_symm_apply.mp h |>.trans (finSuccEquiv_symm_some i)
                rw [eq];simp [ends,index]
    · cases h:(finSuccEquivLast j) with
      | none=>have eq:j=Fin.last n:=(finSuccEquivLast.apply_eq_iff_eq_symm_apply.mp h).trans finSuccEquivLast_symm_none
              rw [eq];simp [ends,index]
      | some i=>have eq:j=i.castSucc:=(finSuccEquivLast.apply_eq_iff_eq_symm_apply.mp h).trans (finSuccEquivLast_symm_some i)
                rw [eq];simp [ends,index]
    · simp [ends,index]
    · cases h:literal i <;> simp [ends,index,h]
  right_inv q:=by
    rcases q with ⟨_|⟨i,t⟩,s⟩ <;> cases s
    · rfl
    · simp [ends,index]
    · cases t <;> simp [ends,index]
    · cases t <;> cases h:literal i <;> simp [ends,index,h]

theorem geometry (h c:ℕ):
    2*(h*Fintype.card (Inc (2*c)))=(4*(2*c+1)-2)*h ∧
    h*Fintype.card (Target (2*c))=h*(2*(2*c+1)-1):=by
  have a:4*(2*c+1)-2=8*c+2:=by omega
  have b:2*(2*c+1)-1=4*c+1:=by omega
  rw [a,b];simp [Inc,Target,Fintype.card_prod];constructor <;> ring_nf;simp

theorem outgoing (i:Fin n):matchPort n (.inl i.succ,false)=(some (i,true),false):=by
  change ends n (.inl i.succ,false)=_;simp [ends]
theorem incoming (i:Fin n):matchPort n (.inl i.castSucc,true)=(some (i,false),false):=by
  change ends n (.inl i.castSucc,true)=_;simp [ends]

#print axioms unique
#print axioms odd_value
#print axioms matchPort
#print axioms geometry
end Paper7.PermissionUniversalAux
