import PreparedCallbackRows
import RaggedRecordReader
import FramedRecordCount

namespace SharpETH.Fixed.PreparedBank
noncomputable section
open Paper7.NativeDfsControl.Files
open SharpETH.Fixed.Incidence
open SharpETH.Fixed.Producer

def records {N : Nat} (s : CallbackShape N) (q : Fin N → Signature) : List Word :=
  List.ofFn (fun j=>pair (s.id j) (q j).code)

@[simp] theorem records_length {N : Nat} (s : CallbackShape N) (q : Fin N → Signature) :
    (records s q).length=N := by simp [records]

def sourceFile {N : Nat} (s : CallbackShape N) (q : Fin N → Signature) (n : Nat) : Word :=
  pair (tally n) (serial (records s q))

/-- A physically framed whole record bank suffices; the collector's
indexed callbacks and vertex-count reader are not caller promises. -/
theorem actual_descriptor_file (B : Nat) {I : Type} (n nv : I → Nat)
    (s : ∀ i, CallbackShape (nv i)) (q : ∀ i, Fin (nv i) → Signature)
    (sb : ∀ i,(s i).bound=B) (pos : ∀ i,0<nv i)
    (hw : ∀ i j,(q i j).signs.length=2*B)
    (hd : ∀ i j,(q i j).degree=(s i).degree j)
    (correct : ∀ i j b,b.length=(s i).degree j → (q i j).eval b=(s i).eval j b) :
    Computes (fun i=>sourceFile (s i) (q i) (n i)) (fun i=>NativeCallbackBank.descriptor (s i) (n i)) := by
  let src := fun i=>sourceFile (s i) (q i) (n i)
  let rs := fun i=>records (s i) (q i)
  let payload := fun i=>serial (rs i)
  have body : Prints src payload := (copy src).second
  have width : Prints src (fun i=>tally (n i)) := (copy src).first
  have num := body.computes.then_ (count_framed_records.reindex rs)
  have num' : Computes src (fun i=>tally (nv i)) := num.congr (fun _=>by simp [rs])
  let J := Σ i : I, Fin (nv i)
  let query : J → Word := fun z=>pair (src z.1) (tally z.2.val)
  have prep := (((copy query).first.then_ (body.reindex (fun z : J=>z.1))).both (copy query).second).computes
  let addr : J → Σ r : List Word, Fin r.length := fun z=>⟨rs z.1, ⟨z.2.val,by simp [rs,z.2.isLt]⟩⟩
  have callback : Computes query (fun z=>pair ((s z.1).id z.2) (q z.1 z.2).code) := by
    apply (prep.then_ (read_serial.reindex addr)).congr
    intro z
    simp [addr,rs,records,List.get_eq_getElem]
  exact actual_descriptor B src n nv s q sb pos hw hd correct num' width.computes callback

#print axioms actual_descriptor_file
end
end SharpETH.Fixed.PreparedBank
