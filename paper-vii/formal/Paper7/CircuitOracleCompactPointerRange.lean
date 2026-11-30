import Paper7.CircuitOracleCompactParameters

namespace Paper7.CircuitLanguages.Relativized.Gates.CompactFile
open SharedCircuit Counter.MarkScan CompactWords

def AddressFits (B end_ : ℕ) (bits : Word):Prop:=∃a<end_,bits=CircuitEncoding.Code.field B a
theorem safe_arg (B : ℕ) (port : Arg w n) (z : Word) (mem:z∈(arg B port).filterMap Token.field):AddressFits B (w+n) z:=by
  cases port with
  | inl=>simp [arg,Token.field] at mem
  | inr v=>exact ⟨_,CircuitEncoding.Code.address_lt v,by simpa [arg,Token.field,ptr] using mem⟩
theorem safe_gate (B : ℕ) (g : Op w n) (z : Word) (mem:z∈(gate B g).filterMap Token.field):AddressFits B (w+n) z:=by
  cases g with
  | ordinary g=>
    cases g with
    | constant=>simp [gate,ordinary,Token.field,zero] at mem
    | unary f v=>exact ⟨_,CircuitEncoding.Code.address_lt v,by simpa [gate,ordinary,Token.field,ptr,zero] using mem⟩
    | binary f v u=>
      simp [gate,ordinary,Token.field,ptr] at mem
      rcases mem with a|b
      · exact ⟨_,CircuitEncoding.Code.address_lt v,a⟩
      · exact ⟨_,CircuitEncoding.Code.address_lt u,b⟩
  | ask ports=>
    simp only [gate,List.filterMap_cons,Token.field,List.filterMap_flatMap,List.mem_flatMap] at mem
    rcases mem with ⟨a,ha,mem⟩
    exact safe_arg B a z mem
theorem safe_table (B : ℕ) (p : Program (Op w) n) (z : Word) (mem:z∈(groups B p).flatten.filterMap Token.field):AddressFits B (w+n) z:=by
  induction p with
  | empty=>simp [groups] at mem
  | @push n p g ih=>
    simp only [groups,List.flatten_cons,List.filterMap_append,List.mem_append] at mem
    obtain ⟨a,lt,id⟩:=mem.elim (safe_gate B g z) ih
    exact ⟨a,by omega,id⟩

theorem actual (C : Circuit w) (p : Fin (entries C).length) (live_:live (memory (entries C)) p.val=true):
    CompactWords.num (memory (entries C)) p.val (CircuitEncoding.Code.width w C.gates)<w+C.gates:=by
  let xs:=entries C
  let B:=CircuitEncoding.Code.width w C.gates
  let z:=slice xs p.val B
  have ptr_:liveEntry xs[p.val]=true:=((position xs p.val p.isLt).1).symm.trans live_
  have member_:z∈gather B xs:=(occurrence B (Nat.succ_pos _) xs z).mpr ⟨p,ptr_,rfl⟩
  have full:gather B xs=(groups B C.table).flatten.filterMap Token.field++[CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)]:=all_pointers C
  rw [full,List.mem_append,List.mem_singleton] at member_
  have bounded:AddressFits B (w+C.gates) z:=member_.elim (safe_table B C.table z) (fun eq=>⟨_,CircuitEncoding.Code.address_lt C.output,eq⟩)
  obtain ⟨a,ha,word⟩:=bounded
  have fit:a<2^B:=by have lim:=CircuitEncoding.Code.room w C.gates;dsimp [B];omega
  have value_:digits (memory xs) p.val B=FiniteThreshold.digits B a:=List.ofFn_inj.mp ((window_field C p ptr_).trans word)
  change FiniteThreshold.number (digits (memory xs) p.val B)<_
  rw [value_,FiniteThreshold.number_digits B a fit];exact ha
end Paper7.CircuitLanguages.Relativized.Gates.CompactFile
#print axioms Paper7.CircuitLanguages.Relativized.Gates.CompactFile.actual


