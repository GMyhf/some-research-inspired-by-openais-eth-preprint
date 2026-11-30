import ActualVertexPort
import PreparedCallbackNative

namespace SharpETH.Fixed.PreparedBank
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpETH.Fixed.Producer

def flagIndex {B : Nat} (i : Fin (2*B)) : Fin B := ⟨i.val/2,by have h:=i.isLt;omega⟩
def flagSign {B : Nat} (i : Fin (2*B)) : Bool := decide (i.val%2=1)

def clauseFlags (B : Nat) (a : ExternalClause) : Word :=
  List.ofFn (fun i : Fin (2*B)=>hit B (flagIndex i) (flagSign i) a)

theorem fixed_collect {I J : Type} {src : I→Word} (p : J→I→Word)
    (one : ∀ j, Computes src (p j)) (l : List J) :
    Computes src (fun i=>l.flatMap (fun j=>p j i)) := by
  induction l with
  | nil => exact (constant src []).computes
  | cons j l ih => exact (one j).append ih

theorem actual_clause_flags (B : Nat) :
    Computes (fun a : ExternalClause=>a.p.source) (clauseFlags B) := by
  apply (fixed_collect (fun i : Fin (2*B) => fun a : ExternalClause=> [hit B (flagIndex i) (flagSign i) a])
    (fun i=>actual_port_sign B (flagIndex i) (flagSign i)) (List.finRange (2*B))).congr
  intro a
  have eq (l : List (Fin (2*B))) :
      l.flatMap (fun j=>[hit B (flagIndex j) (flagSign j) a]) =
      l.map (fun j=>hit B (flagIndex j) (flagSign j) a) := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [ih]
  rw [eq]
  simp [List.finRange, clauseFlags, Function.comp_def]

def clauseSignature (B : Nat) (a : ExternalClause) : Signature :=
  ⟨a.keys.length,0,clauseFlags B a⟩

theorem actual_clause_degree :
    Computes (fun a : ExternalClause=>a.p.source) (fun a=>tally a.keys.length) :=
  encoded_external_keys.then_ (count_framed_records.reindex ExternalClause.keys)

theorem actual_clause_code (B : Nat) :
    Computes (fun a : ExternalClause=>a.p.source) (fun a=>(clauseSignature B a).code) := by
  exact actual_clause_degree.both
    ((constant (fun a : ExternalClause=>a.p.source) (tally 0)).computes.both (actual_clause_flags B))

/-- Given the id printer on the same raw context, the signed row code is
compiled without supplied degree, sign flags, or local truth values. -/
theorem actual_clause_record (B : Nat) {I : Type} (src id : I → Word)
    (a : I → ExternalClause) (idPrint : Computes src id)
    (addressPrint : Computes src (fun i=>(a i).p.source)) :
    Computes src (fun i=>pair (id i) (clauseSignature B (a i)).code) :=
  idPrint.both (addressPrint.then_ ((actual_clause_code B).reindex a))

#print axioms actual_clause_flags
#print axioms actual_clause_degree
#print axioms actual_clause_code
#print axioms actual_clause_record
end
end SharpETH.Fixed.PreparedBank



