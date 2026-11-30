import Paper7.NativeBarrierExplicitMarks
import Paper7.NativeBarrierRootCost
import Paper7.CircuitEncodingFields

/-! Explicit graph records retain every physical wire, its two actual
endpoint names, its packet and slot, both full labels, the ordered
distinguished port and the original small unary tables. -/
noncomputable section
namespace Paper7.NativeBarrierCompact
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier NativeBarrierSeats
open NativeDfsControl.Files
open CircuitEncoding.Code
attribute [local instance] Classical.propDecidable

abbrev arity (x:Index):ℕ:=x.k+1
def count (x:Index):ℕ:=64^arity x*64^arity x*copies x.h*2^arity x
abbrev Wire (x:Index):Type:=Wires (NativeBarrierCode.gamma (arity x)) (reserve x.h x.large)
abbrev Pin (x:Index):Type:=Pins (NativeBarrierCode.gamma (arity x)) (reserve x.h x.large)

def numbered (x:Index):Wire x≃Fin (count x):=
  (seating (NativeBarrierCode.gamma (arity x)) (reserve x.h x.large)).trans
    (NativeBarrierCode.seat (arity x) 64 (copies x.h))

theorem count_mass (x:Index):count x=mass x.h:=by
  unfold count arity
  rw [x.k_value]
  unfold mass classes height packet
  rw [two_mul,pow_add]
  ring

def owner (x:Index):Wire x→Unit⊕Pin x:=Sum.elim (fun _=>.inl ()) Sum.inr
def column (x:Index):Unit⊕Pin x→ℕ:=Sum.elim (fun _=>0) (fun j=>(numbered x (.inr j)).val+1)

theorem column_injective (x:Index):Function.Injective (column x):=by
  intro a b eq
  cases a with
  | inl a=>cases b with
    | inl b=>rfl
    | inr b=>change 0=(numbered x (.inr b)).val+1 at eq;omega
  | inr a=>cases b with
    | inl b=>change (numbered x (.inr a)).val+1=0 at eq;omega
    | inr b=>
      have h:(numbered x (.inr a)).val=(numbered x (.inr b)).val:=by
        change _+1=_+1 at eq
        omega
      have ab:=numbered x |>.injective (Fin.ext h)
      exact congrArg Sum.inr (Sum.inr.inj ab)

def port (x:Index):Wire x→ℕ:=Sum.elim (fun i=>(finSumFinEquiv i).val) (fun _=>0)
def main (x:Index):Wire x→Bool:=Sum.elim (fun _=>true) (fun _=>false)
def pin (x:Index) (bits:Ports x.h→Bool):Wire x→Bool:=
  Sum.elim (fun _=>false) (Sum.elim bits (fun _=>false))
def row (x:Index) (bits:Ports x.h→Bool):Wire x→Bool→ℕ
  | .inl i,v=>if v then (if bits i then 2 else 0) else 1
  | .inr (.inl i),v=>if bits i then (if v then 1 else 0) else (if v then 2 else 1)
  | .inr (.inr _),_=>1

theorem row_value {R:Type} [CommRing R] (x:Index) (bits:Ports x.h→Bool) (w:Wire x) (v:Bool):
    (row x bits w v:R)=NativeBarrierHost.row (NativeBarrierCode.gamma (arity x))
      (reserve x.h x.large) bits w v:=by
  rcases w with i|i|i
  · cases h:bits i <;> cases v <;> simp [row,NativeBarrierHost.row,h]
  · cases h:bits i <;> cases v <;> simp [row,NativeBarrierHost.row,h]
  · simp [row,NativeBarrierHost.row]

theorem row_small (x:Index) (bits:Ports x.h→Bool) (w:Wire x) (v:Bool):row x bits w v<4:=by
  rcases w with i|i|i
  · cases h:bits i <;> cases v <;> simp [row,h]
  · cases h:bits i <;> cases v <;> simp [row,h]
  · simp [row]

def numbers (x:Index) (w:Wire x):Fin 7→ℕ:=
  let z:=seating (NativeBarrierCode.gamma (arity x)) (reserve x.h x.large) w
  ![(numbered x w).val,column x (owner x w),
    (NativeBarrierCode.packet (arity x) 64 (copies x.h) z.1).val,z.2.val,
    (NativeBarrierCode.word (arity x) 64 (cell z).1).val,
    (NativeBarrierCode.word (arity x) 64 (cell z).2).val,port x w]

def width (h:ℕ):ℕ:=2*Nat.clog 2 (h+2)+1
def fields {k:ℕ} (W:ℕ) (ns:Fin k→ℕ):List Bool:=(List.ofFn (fun j=>field W (ns j))).flatten
def record (x:Index) (bits:Ports x.h→Bool) (w:Wire x):List Bool:=
  fields (width x.h) (numbers x w)++
    (field 2 (row x bits w false)++(field 2 (row x bits w true)++[main x w,pin x bits w]))
def records (i:Input_):List Bool:=
  (List.ofFn (fun j:Fin (count i.1)=>record i.1 i.2 ((numbered i.1).symm j))).flatten
def file (i:Input_):List Bool:=pair (Source.source i) (records i)

theorem flatten_length {α:Type} {k W:ℕ} (f:Fin k→List α) (each:∀j,(f j).length=W):
    (List.ofFn f).flatten.length=k*W:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,each]
    rw [ih (fun j=>f j.succ) (fun j=>each j.succ)]
    ring

theorem fields_length {k:ℕ} (W:ℕ) (ns:Fin k→ℕ):(fields W ns).length=k*W:=
  flatten_length _ (fun j=>field_length W (ns j))

theorem record_length (x:Index) (bits:Ports x.h→Bool) (w:Wire x):
    (record x bits w).length=7*width x.h+6:=by
  simp only [record,List.length_append,fields_length,field_length,List.length_cons,List.length_nil]

theorem records_length (i:Input_):(records i).length=mass i.1.h*(7*width i.1.h+6):=by
  rw [records,flatten_length _ (fun _=>record_length ..),count_mass]

theorem file_length (i:Input_):(file i).length=8*i.1.h+mass i.1.h*(7*width i.1.h+6)+3:=by
  rw [file,NativeDfsLeaf.Product.pair_size,Source.source_length,records_length]
  omega

theorem root_from_file:Computes file (fun i=>(NativeBarrierFamily.root i.1 i.2).answer):=
  (fst_ Source.source records).computes.then_ Source.original

end Paper7.NativeBarrierCompact
#print axioms Paper7.NativeBarrierCompact.file_length
#print axioms Paper7.NativeBarrierCompact.root_from_file
