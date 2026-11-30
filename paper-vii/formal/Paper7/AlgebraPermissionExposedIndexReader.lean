import Paper7.AlgebraPermissionExposedBitPacket

/-! Decode the exact issued bit list from a single self-delimiting
physical packet. The decoder reads each actual enabled MSB field and
all occupied bytes of the unrepeated host, including trailing zeros. -/
namespace Paper7.PermissionExposedIndexReader
open CircuitEncoding.Code DefinitionalCNF CNFCloning PermissionBareHeader PermissionExposedIndexMenu
  PermissionExposedWriteLoop PermissionExposedBitPacket PermissionBareLayoutContinuation PermissionExposedGeometry
open scoped Classical

def scan (w:ℕ):ℕ→List Bool→Option (List ℕ×List Bool)
  | 0,s=>some ([],s)
  | _+1,[]=>none
  | n+1,b::s=>do
    let item←readNumber w s
    let tail←scan w n item.2
    return (if b then item.1::tail.1 else tail.1,tail.2)

theorem records (w n:ℕ) (xs:List ℕ) (rest:List Bool) (fit:∀i∈xs,i<2^w):
    scan w xs.length (xs.flatMap (record w n)++rest)=some (xs.filter (fun i=>decide (i<n)),rest):=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    rw [List.length_cons,List.flatMap_cons,List.append_assoc]
    change (do let hdr←readNumber w (field w i++_);let tail←scan w xs.length hdr.2;return (if decide (i<n) then hdr.1::tail.1 else tail.1,tail.2))=_
    rw [read_field w i (fit i (List.mem_cons_self ..))]
    dsimp only [Option.bind_some,bind,Prod.fst,Prod.snd]
    rw [ih (fun z hz=>fit z (List.mem_cons_of_mem i hz))]
    simp only [List.filter_cons];split <;> rfl

def read_ (xs:List Bool):Option ((List Bool×List ℕ)×List Bool):=do
  let h←readUnary xs
  let w←readUnary h.2
  let t←scan w.1 (w.1-1) (w.2.drop h.1)
  return ((w.2.take h.1,t.1),t.2)

theorem decoded (host tail:List Bool) (n N:ℕ) (fits:n≤N):
    read_ (frame host (N+1) (table (N+1) n N)++tail)=some ((host,List.range n),tail):=by
  let menu:=table (N+1) n N;let remain:=host++(menu++tail)
  have root:frame host (N+1) menu++tail=List.replicate host.length true++false::(List.replicate (N+1) true++false::remain):=by
    simp only [frame,delimiter,remain,List.append_assoc,List.cons_append,List.nil_append]
  change read_ (frame host (N+1) menu++tail)=_
  rw [root,read_,unary_ok];dsimp only [Option.bind_some,bind,Prod.fst,Prod.snd]
  rw [unary_ok];dsimp only [Option.bind_some,bind,Prod.fst,Prod.snd,Nat.add_sub_cancel]
  have data:remain.drop host.length=menu++tail:=List.drop_left
  have pre:remain.take host.length=host:=List.take_left
  rw [data,pre]
  have values:=records (N+1) n (List.range N) tail (fun i hi=>(List.mem_range.mp hi).trans (by have:=Nat.lt_two_pow_self (n:=N+1);omega))
  rw [List.length_range,NativeMeasuredSlice.smaller n N fits] at values
  change scan (N+1) N (menu++tail)=some (List.range n,tail) at values
  change (scan (N+1) N (menu++tail)).bind _=_
  rw [values];rfl

theorem original {n:ℕ} (G:CNF (Fin n)) (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3) (p P dt:ℕ) (tail:List Bool):
    read_ (packet G small three p P dt++tail)=some ((PermissionExposedNativeHost.record G small three,List.range (PermissionExposedRun.precision G p P dt)),tail):=
  decoded _ _ _ _ (PermissionExposedBitSlots.real_price G p P dt).2

#print axioms original
end Paper7.PermissionExposedIndexReader
