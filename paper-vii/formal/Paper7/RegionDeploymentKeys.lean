import Paper7.NativeDfsArchiveAppend
import Paper7.NativeDfsArchiveIndex
import Paper7.NativePublicBinaryFiles
import Paper7.RegionTableAddress
/-! A physical table key for a region and its complete interface. The
two public binary headers and the explicit padding share one width.
Lookup returns occupied zero bits as part of the saved value. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Archive FiniteThreshold
open CircuitEncoding WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Key (U:ℕ) where
  vertex:ℕ
  ports:Word
  numbered:vertex<2^U
  fits:ports.length≤U
  deriving DecidableEq

def width (U:ℕ):=U+U+U
def Key.bytes (q:Key U):Word:=
  Code.field U q.vertex++(Code.field U q.ports.length++(q.ports++List.replicate (U-q.ports.length) false))
def Key.bits (q:Key U):Archive.Key (width U):=fun i=>q.bytes[i.val]?.getD false

theorem Key.size (q:Key U):q.bytes.length=width U:=by
  simp only [Key.bytes,List.length_append,Code.field_length,List.length_replicate,width];have:=q.fits;omega
theorem Key.spelled (q:Key U):List.ofFn q.bits=q.bytes:=by
  apply List.ext_getElem
  · rw [List.length_ofFn,q.size]
  · intro i a b;simp [Key.bits,b]

theorem Key.eq_of_bits (x y:Key U) (same:x.bits=y.bits):x=y:=by
  have words:x.bytes=y.bytes:=x.spelled.symm.trans ((congrArg List.ofFn same).trans y.spelled)
  have f:=Tables.split_equal _ _ _ _ (by rw [Code.field_length,Code.field_length]) words
  have g:=Tables.split_equal _ _ _ _ (by rw [Code.field_length,Code.field_length]) f.2
  have vid:x.vertex=y.vertex:=Tables.field_inj U _ _ x.numbered y.numbered f.1
  have wid:x.ports.length=y.ports.length:=Tables.field_inj U _ _ (x.fits.trans_lt Nat.lt_two_pow_self) (y.fits.trans_lt Nat.lt_two_pow_self) g.1
  have eq: x.ports=y.ports:=(Tables.split_equal _ _ _ _ wid g.2).1
  cases x;cases y;simp_all

theorem zero_word {α:Type} {src:α→Word} {n:α→ℕ} (size_:Prints src (fun x=>tally (n x))):
    Prints src (fun x=>List.replicate (n x) false):=by
  apply (size_.then_ (substitute _ (fun _=>[false]))).congr;intro x
  rw [←List.map_eq_flatMap,List.map_const'];simp only [tally,List.length_replicate]

theorem key_file {α:Type} {src:α→Word} (U:α→ℕ) (q:(x:α)→Key (U x))
    (limit:Prints src (fun x=>tally (U x))) (name:Prints src (fun x=>tally (q x).vertex)) (pins:Prints src (fun x=>(q x).ports)):
    Prints src (fun x=>List.ofFn (q x).bits):=by
  have v:=NativePublicNumbers.binary_from src U _ (fun x=>(q x).numbered) limit name
  have a:=NativePublicNumbers.binary_from src U (fun x=>(q x).ports.length) (fun x=>(q x).fits.trans_lt Nat.lt_two_pow_self) limit pins.length_
  let env:=fun x:α=>![U x,(q x).ports.length]
  have params (i:Fin 2):Prints src (fun x=>tally (env x i)):=by
    fin_cases i
    · exact limit
    · exact pins.length_
  have rest:=term src (by decide:2≤252) env params ((Term.var 0).minus (.var 1))
  apply (v.append (a.append (pins.append (zero_word rest)))).congr;intro x;exact (Key.spelled _).symm

abbrev Sheet (U:ℕ):=List (Key U×Word)
def frames_ (s:Sheet U):List (Archive.Frame (width U)):=s.map (fun row=>(row.1.bits,row.2))
def bank (s:Sheet U):Word:=Archive.book (frames_ s)
def fetched (q:Key U) (s:Sheet U):Word:=Archive.read_ q.bits (frames_ s)

theorem fresh (q:Key U) (s:Sheet U) (different:∀v∈s,q≠v.1):fetched q s=[]:=by
  induction s with
  | nil=>rfl
  | cons p s ih=>
    have diff:q.bits≠p.1.bits:=fun e=>different p (List.mem_cons_self ..) (Key.eq_of_bits _ _ e)
    have tail:=ih (fun v e=>different v (List.mem_cons_of_mem _ e))
    change (if q.bits=p.1.bits then p.2 else [])++fetched q s=[]
    rw [if_neg diff,tail];rfl

theorem fetched_append (q:Key U) (s:Sheet U) (k:Key U) (b:Word):
    fetched q (s++[(k,b)])=fetched q s++(if q=k then b else []):=by
  classical
  by_cases eq:q=k
  · subst k;simp [fetched,frames_,Archive.read_]
  · have diff:q.bits≠k.bits:=fun e=>eq (Key.eq_of_bits _ _ e)
    simp [fetched,frames_,Archive.read_,diff,eq]

theorem lookup_file {α:Type} {src:α→Word} (U:α→ℕ) (q:(x:α)→Key (U x)) (s:(x:α)→Sheet (U x))
    (key_:Prints src (fun x=>List.ofFn (q x).bits)) (book_:Prints src (fun x=>bank (s x))):
    Prints src (fun x=>fetched (q x) (s x)):=
  (key_.both book_).then_ (Archive.read_book (width∘U) (fun x=>(q x).bits) (fun x=>frames_ (s x)))

theorem store_file {α:Type} {src:α→Word} (U:α→ℕ) (q:(x:α)→Key (U x)) (s:(x:α)→Sheet (U x)) (bs:α→Word)
    (key_:Prints src (fun x=>List.ofFn (q x).bits)) (book_:Prints src (fun x=>bank (s x))) (word_:Prints src bs):
    Prints src (fun x=>bank (s x++[(q x,bs x)])):=by
  apply (Archive.append_frame (width∘U) (fun x=>frames_ (s x)) (fun x=>(q x).bits) bs book_ key_ word_).congr
  intro x;simp only [bank,frames_,List.map_append,List.map_cons,List.map_nil]

end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.lookup_file
#print axioms Paper7.RegionHierarchy.Deployment.store_file
