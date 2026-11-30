import Paper7.NativePhysicalStreamMap
import Paper7.CircuitBlocksBoundaryPlainPlan

/-! Decode one fixed-width symbol directly from the marked bits in its
public file. A finite decision tree has one branch for each bit. -/
noncomputable section
namespace Paper7.NativeDfsTokenScan
open NativeBinary NativePhysicalSlots.Stream WordSimulation.MultiTape Streaming CounterCode.Stmt.Emitter Public

def spell (A:Alphabet α w) (t:α):List Bool:=List.ofFn (A.put t)
def read_ (A:Alphabet α w) (xs:List Bool):α:=A.get (fun i=>xs[i.val]?.getD false)
theorem recognized (A:Alphabet α w) (t:α):read_ A (spell A t)=t:=by
  apply Eq.trans _ (A.exact t);apply congrArg A.get;funext i
  simp only [spell,List.getElem?_ofFn,i.isLt,dif_pos,Option.getD_some]

def bits (a:Term k):(w:ℕ)→(List Bool→Plan k)→Plan k
  | 0,body=>body []
  | n+1,body=>switch (.read a) (bits (a.plus (.constant 1)) n (fun xs=>body (true::xs)))
    (bits (a.plus (.constant 1)) n (fun xs=>body (false::xs)))

theorem bit_word (a:Term k) (w:ℕ) (body:List Bool→Plan k) (U:ℕ) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (fits:a.eval v+w≤C):text_ U m C (bits a w body) v=text_ U m C (body (view m (a.eval v) w)) v:=by
  induction w generalizing a body with
  | zero=>rfl
  | succ n ih=>
    have room:(a.plus (.constant 1)).eval v+n≤C:=by change a.eval v+1+n≤C;omega
    have cond:(PermissionBareRecordRelation.Rel.read a).holds v m C↔m (a.eval v)=true:=and_iff_right (by omega)
    rw [bits,switch_,cond]
    cases b:m (a.eval v) with
    | false=>rw [if_neg (by decide : false≠true),ih _ _ room];change _=text_ U m C (body (m (a.eval v)::view m (a.eval v+1) n)) v;rw [b];rfl
    | true=>rw [if_pos rfl,ih _ _ room];change _=text_ U m C (body (m (a.eval v)::view m (a.eval v+1) n)) v;rw [b];rfl

def stream (A:Alphabet α w) (send:α→List Bool) (N:Term k):Plan k:=
  select_ (.pure_ (.eq ((.constant w : Term (k+1)).times index) N.up))
    (times index (bits ((.constant w : Term (k+2)).times index) w (fun xs=>literal (send (read_ A xs)))))

theorem data_length (A:Alphabet α w) (ts:List α):(ts.flatMap (spell A)).length=w*ts.length:=by
  induction ts with
  | nil=>simp
  | cons t ts ih=>simp only [List.flatMap_cons,List.length_append,spell,List.length_ofFn,List.length_cons,Nat.mul_succ] at *;omega

theorem data_cell (A:Alphabet α w) (ts:List α) (m:ℤ→Bool) (a:ℕ)
    (raw:view m a (ts.flatMap (spell A)).length=ts.flatMap (spell A)):
    ∀i:Fin ts.length,view m (a+w*i.val) w=spell A (ts.get i):=by
  induction ts generalizing a with
  | nil=>intro i;exact i.elim0
  | cons t ts ih=>
    obtain ⟨head_,tail_⟩:=view_split m a (spell A t) (ts.flatMap (spell A)) raw
    have len:(spell A t).length=w:=List.length_ofFn
    rw [len] at head_ tail_
    intro i;cases i using Fin.cases with
    | zero=>simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,List.get_cons_zero] using head_
    | succ i=>simpa only [Fin.val_succ,Nat.mul_succ,List.get_cons_succ,Nat.add_assoc,Nat.add_comm w (w*i.val)] using ih _ tail_ i

end Paper7.NativeDfsTokenScan
#print axioms Paper7.NativeDfsTokenScan.bit_word
#print axioms Paper7.NativeDfsTokenScan.data_cell
