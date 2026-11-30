import Paper7.NativeBarrierCompactBounds

noncomputable section
namespace Paper7.NativeBarrierCompact
open NativeBarrierFamily NativeBarrier
open CircuitEncoding.Code

def parseFields (W:ℕ):(k:ℕ)→List Bool→Option ((Fin k→ℕ)×List Bool)
  | 0,xs=>some (Fin.elim0,xs)
  | k+1,xs=>do
      let (n,ys)←readNumber W xs
      let (ns,zs)←parseFields W k ys
      return (Fin.cons n ns,zs)

theorem fields_succ (W:ℕ) (ns:Fin (k+1)→ℕ):
    fields W ns=field W (ns 0)++fields W (fun j=>ns j.succ):=by
  rw [fields,List.ofFn_succ,List.flatten_cons]
  rfl

theorem parse_fields (W:ℕ) (ns:Fin k→ℕ) (fits:∀j,ns j<2^W) (tail:List Bool):
    parseFields W k (fields W ns++tail)=some (ns,tail):=by
  induction k with
  | zero=>
    simp only [fields,List.ofFn_zero,List.flatten_nil,List.nil_append,parseFields]
    congr
    exact funext (fun j=>j.elim0)
  | succ k ih=>
    rw [fields_succ,List.append_assoc,parseFields,read_field W (ns 0) (fits 0)]
    change (do
      let (ns_,ys)←parseFields W k (fields W (fun j=>ns j.succ)++tail)
      return (Fin.cons (ns 0) ns_,ys))=some (ns,tail)
    rw [ih (fun j=>ns j.succ) (fun j=>fits j.succ)]
    have same:Fin.cons (ns 0) (fun j=>ns j.succ)=ns:=by
      funext j
      exact Fin.cases rfl (fun _=>rfl) j
    change some (Fin.cons (ns 0) (fun j=>ns j.succ),tail)=some (ns,tail)
    rw [same]

structure Stored where
  coordinates:Fin 7→ℕ
  rowZero:ℕ
  rowOne:ℕ
  distinguished:Bool
  pinValue:Bool

def stored (x:Index) (bits:Ports x.h→Bool) (w:Wire x):Stored:=
  ⟨numbers x w,row x bits w false,row x bits w true,main x w,pin x bits w⟩

def parseRecord (W:ℕ) (xs:List Bool):Option (Stored×List Bool):=do
  let (ns,ys)←parseFields W 7 xs
  let (a,zs)←readNumber 2 ys
  let (b,rs)←readNumber 2 zs
  match rs with
  | m::p::tail=>return (⟨ns,a,b,m,p⟩,tail)
  | _=>none

theorem parse_record (x:Index) (bits:Ports x.h→Bool) (w:Wire x) (tail:List Bool):
    parseRecord (width x.h) (record x bits w++tail)=some (stored x bits w,tail):=by
  simp only [record,List.append_assoc,parseRecord,parse_fields _ _ (numbers_fit x w),
    read_field 2 _ (row_small x bits w false),read_field 2 _ (row_small x bits w true),
    bind,Option.bind,List.cons_append,List.nil_append]
  rfl

def parseRecords (W:ℕ):ℕ→List Bool→Option (List Stored×List Bool)
  | 0,xs=>some ([],xs)
  | k+1,xs=>do
      let (r,ys)←parseRecord W xs
      let (rs,zs)←parseRecords W k ys
      return (r::rs,zs)

theorem parse_rows (x:Index) (bits:Ports x.h→Bool) (ws:List (Wire x)) (tail:List Bool):
    parseRecords (width x.h) ws.length (ws.flatMap (record x bits)++tail)=
      some (ws.map (stored x bits),tail):=by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,parseRecords,parse_record,
      bind,Option.bind,ih,List.map_cons]
    rfl

theorem records_as_rows (i:Input_):records i=
    (List.ofFn (numbered i.1).symm).flatMap (record i.1 i.2):=by
  rw [List.flatMap_def,List.map_ofFn]
  rfl

theorem parsed_all (i:Input_) (tail:List Bool):
    parseRecords (width i.1.h) (count i.1) (records i++tail)=
      some (List.ofFn (fun j:Fin (count i.1)=>stored i.1 i.2 ((numbered i.1).symm j)),tail):=by
  rw [records_as_rows]
  have answer:=parse_rows i.1 i.2 (List.ofFn (numbered i.1).symm) tail
  simpa only [List.length_ofFn,List.map_ofFn] using answer

end Paper7.NativeBarrierCompact
#print axioms Paper7.NativeBarrierCompact.parsed_all
