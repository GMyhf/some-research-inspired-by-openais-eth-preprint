import Paper7.AlgebraPermissionBalancedCut

/-! The live state is really sent across each boundary. A transcript fixes
every crossing word; the sender checks it using only its own half. This
directly factors the output matrix, for unequal widths and arbitrary
fixed alternations. -/
namespace Paper7.PermissionStreamProtocol
open Finset PermissionBalancedCut PermissionBalancedFour PermissionBalancedMinor
open scoped Classical
abbrev Word (b:ℕ):=Fin b→Bool

inductive Flow (X Y:Type):Type→Type 1 where
  | finishLeft {S:Type} (result:X→S→Bool):Flow X Y S
  | finishRight {S:Type} (result:Y→S→Bool):Flow X Y S
  | left {S:Type}{b:ℕ}(send:X→S→Word b)(next:Flow X Y (Word b)):Flow X Y S
  | right {S:Type}{b:ℕ}(send:Y→S→Word b)(next:Flow X Y (Word b)):Flow X Y S

variable {X Y S:Type}
def run: {S:Type}→Flow X Y S→S→X→Y→Bool
  | _,.finishLeft f,s,x,_=>f x s
  | _,.finishRight f,s,_,y=>f y s
  | _,.left send p,s,x,y=>run p (send x s) x y
  | _,.right send p,s,x,y=>run p (send y s) x y

def bill: {S:Type}→Flow X Y S→ℕ
  | _,.finishLeft _ | _,.finishRight _=>0
  | _,.left (b:=b) _ p | _,.right (b:=b) _ p=>b+bill p

def Transcript:{S:Type}→Flow X Y S→Type
  | _,.finishLeft _ | _,.finishRight _=>Unit
  | _,.left (b:=b) _ p | _,.right (b:=b) _ p=> Word b×Transcript p

instance finiteTranscript : {S:Type}→(p:Flow X Y S)→Fintype (Transcript p)
  | _,.finishLeft _ | _,.finishRight _=>inferInstanceAs (Fintype Unit)
  | _,.left (b:=b) _ p | _,.right (b:=b) _ p=>@instFintypeProd (Word b) (Transcript p) inferInstance (finiteTranscript p)

theorem count (P:Flow X Y S):Fintype.card (Transcript P)=2^bill P:=by
  induction P with
  | finishLeft | finishRight=>rfl
  | @left S b send p ih=>change Fintype.card (Word b×Transcript p)=2^(b+bill p);simp [Word,ih,pow_add]
  | @right S b send p ih=>change Fintype.card (Word b×Transcript p)=2^(b+bill p);simp [Word,ih,pow_add]

def lval:{S:Type}→(p:Flow X Y S)→S→X→Transcript p→ℚ
  | _,.finishLeft f,s,x=>fun _=>(f x s).toNat
  | _,.finishRight _,_,_=>fun _=>1
  | _,.left send p,s,x=>fun t=>if t.1=send x s then lval p t.1 x t.2 else 0
  | _,.right _ p,_,x=>fun t=>lval p t.1 x t.2

def rval:{S:Type}→(p:Flow X Y S)→S→Y→Transcript p→ℚ
  | _,.finishLeft _,_,_=>fun _=>1
  | _,.finishRight f,s,y=>fun _=>(f y s).toNat
  | _,.left _ p,_,y=>fun t=>rval p t.1 y t.2
  | _,.right send p,s,y=>fun t=>if t.1=send y s then rval p t.1 y t.2 else 0

theorem factor (P:Flow X Y S)(s:S)(x:X)(y:Y):
    ∑t:Transcript P,lval P s x t*rval P s y t=((run P s x y).toNat:ℚ):=by
  induction P with
  | finishLeft f=>change (∑_u:Unit,((f x s).toNat:ℚ)*1)=_;simp; rfl
  | finishRight f=>change (∑_u:Unit,1*((f y s).toNat:ℚ))=_;simp;rfl
  | @left S b send p ih=>
    change (∑z:Word b×Transcript p,(if z.1=send x s then lval p z.1 x z.2 else 0)*rval p z.1 y z.2)=_
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
    exact ih (send x s)
  | @right S b send p ih=>
    change (∑z:Word b×Transcript p,lval p z.1 x z.2*(if z.1=send y s then rval p z.1 y z.2 else 0))=_
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
    exact ih (send y s)

variable {N K:ℕ}(C:Fin N×Fin N→Bool)(root:Fin N)(j:Fin K)
theorem price (P:Flow (Side C false) (Side C true) S)(s:S)(bal:Balanced C)(large:2≤N)
    (correct:∀x y,(run P s x y).toNat=value root j (fill C x y) .decision):
    quota N≤bill P:=by
  obtain ⟨fit,σ,rank⟩:=grid C root j large bal
  let S':=HCSwitch.ring fit σ
  let L:Matrix (Fin (quota N)→Bool) (Transcript P) ℚ:=fun x t=>lval P s (sideBits S' C false x) t
  let R:Matrix (Transcript P) (Fin (quota N)→Bool) ℚ:=fun t y=>rval P s (sideBits S' C true y) t
  have eq:restricted (F:=ℚ) S' C root j .decision=L*R:=by
    ext x y
    change (value root j _ .decision:ℚ)=∑t:Transcript P, L x t*R t y
    rw [←correct];exact (factor P s (sideBits S' C false x) (sideBits S' C true y)).symm
  have bound:2^quota N≤2^bill P:=by
    rw [←rank ℚ .decision,eq,←count P];exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp bound

#print axioms count
#print axioms factor
#print axioms price
end Paper7.PermissionStreamProtocol
