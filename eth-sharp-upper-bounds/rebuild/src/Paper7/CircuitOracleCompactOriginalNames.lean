import Paper7.CircuitOracleCompactOccurrences

namespace Paper7.CircuitLanguages.Relativized.Gates.CompactFile
open SharedCircuit

theorem field_eq (B a b : ℕ) (ha:a<2^B) (hb:b<2^B):CircuitEncoding.Code.field B a=CircuitEncoding.Code.field B b↔a=b:=by
  refine ⟨?_,fun h=>congrArg _ h⟩
  intro eq
  have bits:FiniteThreshold.digits B a=FiniteThreshold.digits B b:=List.ofFn_inj.mp eq
  have v:=congrArg FiniteThreshold.number bits
  simpa only [FiniteThreshold.number_digits B a ha,FiniteThreshold.number_digits B b hb] using v
theorem primary (B : ℕ) (v : CircuitEncoding.Wire (Fin w) n) (i : Fin w) (cap:w+n≤2^B):
    CircuitEncoding.Code.field B i.val=CircuitEncoding.Code.field B (CircuitEncoding.Code.address v)↔v=.inl i:=by
  rw [field_eq B _ _ (i.isLt.trans_le ((Nat.le_add_right w n).trans cap)) ((CircuitEncoding.Code.address_lt v).trans_le cap)]
  cases v with
  | inl j=>simp [CircuitEncoding.Code.address,Fin.ext_iff,eq_comm]
  | inr j=>simp [CircuitEncoding.Code.address];have small:=i.isLt;omega

theorem argument_name (B : ℕ) (v : Arg w n) (i : Fin w) (cap:w+n≤2^B):
    CircuitEncoding.Code.field B i.val∈(arg B v).filterMap Token.field↔Coordinates.name v=some i:=by
  rcases v with b|o
  · simp [arg,Token.field,Coordinates.name]
  · cases o <;>simp [arg,Token.field,ptr,Coordinates.name,primary B _ _ cap]

theorem gate_name (B : ℕ) (g : Op w n) (i : Fin w) (cap:w+n≤2^B):
    CircuitEncoding.Code.field B i.val∈(gate B g).filterMap Token.field↔i∈Coordinates.names g:=by
  cases g with
  | ordinary g=>
    rw [Coordinates.names,CircuitEncoding.names_gate]
    cases g <;>simp [gate,ordinary,ptr,zero,Token.field,CircuitEncoding.Op.parents,primary B _ _ cap,eq_comm (a:=Sum.inl i)]
  | ask ps=>
    simp only [gate,List.filterMap_cons,Token.field,List.filterMap_flatMap,List.mem_flatMap,Coordinates.names,List.mem_filterMap]
    constructor
    · rintro ⟨a,h,yes⟩;exact ⟨a,h,(argument_name B a i cap).mp (List.mem_filterMap.mpr yes)⟩
    · rintro ⟨a,h,yes⟩;exact ⟨a,h,List.mem_filterMap.mp ((argument_name B a i cap).mpr yes)⟩

theorem table_name (B : ℕ) (p : Program (Op w) n) (i : Fin w) (cap:w+n≤2^B):
    CircuitEncoding.Code.field B i.val∈(groups B p).flatten.filterMap Token.field↔i∈Coordinates.allNames p:=by
  induction p with
  | empty=>simp [groups,Coordinates.allNames]
  | @push n p g ih=>
    have fit:w+n≤2^B:=by omega
    simp only [groups,List.flatten_cons,List.filterMap_append,List.mem_append,gate_name B g i fit,ih fit,Coordinates.allNames,or_comm]

theorem original (C : Circuit w) (i : Fin w):let B:=CircuitEncoding.Code.width w C.gates
    CircuitEncoding.Code.field B i.val∈Counter.MarkScan.gather B (Counter.MarkScan.entries C)↔i∈Coordinates.dict C:=by
  let B:=CircuitEncoding.Code.width w C.gates
  have cap:w+C.gates≤2^B:=by have h:=CircuitEncoding.Code.room w C.gates;unfold B;omega
  dsimp only
  rw [Counter.MarkScan.all_pointers,List.mem_append,List.mem_singleton,table_name B C.table i cap,primary B C.output i cap,
    Coordinates.dict,List.mem_dedup,List.mem_append]
  apply or_congr_right
  cases h:C.output <;>simp [CircuitEncoding.outputNames,eq_comm]
end Paper7.CircuitLanguages.Relativized.Gates.CompactFile
#print axioms Paper7.CircuitLanguages.Relativized.Gates.CompactFile.original



