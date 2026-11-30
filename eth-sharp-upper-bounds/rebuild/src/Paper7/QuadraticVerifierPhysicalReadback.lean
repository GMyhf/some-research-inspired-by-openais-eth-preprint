import Paper7.QuadraticVerifierPhysicalSchedule

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

def readRows (m : ℤ→Bool) (n s p d : ℕ):List (List Bool):=
  ((List.finRange s).filter (fun i=>m (flags n s p+(i.val+2):ℕ))).map (fun i=>
    List.ofFn (fun j : Fin (polyCells d)=>m (result n s p d+i.val*polyCells d+j.val:ℕ)))

theorem read_rows (h : Shot) (m : ℤ→Bool) (n s p : ℕ) (size:h.e.length=s) (seen:Seen m n s p h):
    readRows m n s p h.n=(h.e.filter curved).map Tape.encode:=by
  subst s
  have marks_ (i : Fin h.e.length):m (flags n h.e.length p+(i.val+2):ℕ)=curved h.e[i.val]:=by
    have v:=seen.marker (i.val+2) (by have it:=i.isLt;omega)
    have b0:i.val+2≠0:=by omega
    have b1:i.val+2≠1:=by omega
    rw [Shot.tag,tagBit,if_neg b0,if_neg b1,Nat.add_sub_cancel,entry,List.getElem?_eq_getElem i.isLt] at v;exact v
  have bytes (i : Fin h.e.length):List.ofFn (fun j : Fin (polyCells h.n)=>m (result n h.e.length p h.n+i.val*polyCells h.n+j.val:ℕ))=Tape.encode h.e[i.val]:=by
    apply congrArg List.ofFn;funext j;exact (seen.bank i j.val j.isLt).2
  have rebuild:=congrArg (fun ys : List (Poly h.n)=>(ys.filter curved).map Tape.encode) (List.finRange_map_get h.e)
  simp only [List.filter_map,List.map_map,Function.comp_def] at rebuild
  unfold readRows;simp_rw [marks_,bytes];exact rebuild

def readFile (m : ℤ→Bool) (full s : ℕ):ℕ→ℕ→Tape.FinalRows
  | 0,p=>if m (flags full s p) then none else
      if m (flags full s p+1:ℕ) then none else some (0,readRows m full s p 0)
  | n+1,p=>if m (flags full s p) then readFile m full s n (p+1) else
      if m (flags full s p+1:ℕ) then none else some (n+1,readRows m full s p (n+1))

theorem seen_flags (h : Shot) (m : ℤ→Bool) (full s p : ℕ) (obs:Seen m full s p h):
    m (flags full s p)=stateFlag true h.e ∧ m (flags full s p+1:ℕ)=stateFlag false h.e:=by
  constructor
  · simpa only [Nat.add_zero,Shot.tag,tagBit,if_pos rfl] using obs.marker 0 (by omega)
  · simpa only [Shot.tag,tagBit,Nat.one_ne_zero,if_false,if_pos rfl] using obs.marker 1 (by omega)

theorem interpreted (m : ℤ→Bool) (full s p n : ℕ) (qs : List (Poly n)) (size:qs.length=s)
    (obs:marked m full s p (history n qs)):readFile m full s n p=firstFile (history n qs):=by
  induction n generalizing p with
  | zero=>
    let h:Shot:=⟨0,qs⟩;have active:Seen m full s p h:=obs.1
    obtain ⟨first,second⟩:=seen_flags h m full s p active
    have bytes:=read_rows h m full s p ((row_count _ _ le_rfl).trans size) active
    change readFile m full s 0 p=(if stateFlag true h.e then none else h.finish)
    rw [readFile,first,second,Shot.finish,←bytes]
  | succ n ih=>
    let h:Shot:=⟨n+1,qs⟩;have active:Seen m full s p h:=obs.1
    obtain ⟨first,second⟩:=seen_flags h m full s p active
    have bytes:=read_rows h m full s p ((row_count _ _ le_rfl).trans size) active
    let cs:=childRows h.e qs
    have next:=ih (p+1) cs (by simp only [cs,childRows,List.length_map,size]) obs.2
    change readFile m full s (n+1) p=(if stateFlag true h.e then firstFile (history n cs) else h.finish)
    rw [readFile,first,second,Shot.finish,←bytes,next]

def hardware:Family 2:=complete dimT rowT
def port:=((RecordSource.Physical.Producer.rear (2+hardware.recordPrinter.scratch)).slot 3)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem kernel:∃C d : ℕ,∀(n : ℕ) (qs : List (Poly n)),∃t,t≤C*(n+qs.length+1)^d ∧
    let S:=qs.length;let v:=parameters n S;let R:=run hardware.machine (hardware.boot v (NativeBinary.memory (raw qs))) t
    hardware.machine.table[code (read R)]=none ∧
    readFile (fun z=>R.tape port z 0) n S n 0=Tape.summary (reduce n qs):=by
  obtain ⟨C,d,go⟩:=hardware.physical
  refine ⟨C,d,?_⟩;intro n qs
  let s:=qs.length;let v:=parameters n s;let old:=NativeBinary.memory (raw qs)
  have start:Bank old (qs.length*polyCells n) 0 qs:=by
    intro i j hj
    have bound:=Nat.mul_le_mul_right (polyCells n) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at bound
    refine ⟨by omega,?_⟩
    have read_:=original_bit qs i.val i.isLt j hj
    simpa only [Nat.zero_add,entry,List.getElem?_eq_getElem i.isLt,Option.getD_some] using read_
  have table_:=computed dimT rowT v qs old rfl rfl start
  obtain ⟨t,cap,file,halt⟩:=go v (n+s) (by intro i;unfold v parameters;split <;>omega) old
  refine ⟨t,cap,halt,?_⟩
  have eq: (fun z=>(run hardware.machine (hardware.boot v old) t).tape port z 0)=rows 0 old (hardware.rows v):=funext file
  rw [eq];exact (interpreted _ n s 0 n qs rfl table_).trans (source_result n qs)

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.kernel

