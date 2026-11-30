import Paper7.QuantumGateFlags

/-! Rank every original gate prefix on its physically decoded flags.
One program for each of the two fixed opcode menus returns all prefix
counts, including the zero-gate case, directly from the bare file. -/
namespace Paper7.QuantumGateFlags
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateWalk NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open PermissionExposedCompactRank PermissionExposedShiftMachine
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def lengthT:Term 1:=.var 0
def flagLimit:Term 1:=lengthT.plus lengthT
def ranking (keys:List ℕ):Family 1:=.seq (bare (fields keys) flagLimit) (PermissionBarePrefixMachine.grid lengthT lengthT)
def boundary:Term 1:=(PermissionBarePrefixMachine.gridA lengthT lengthT).plus
  ((PermissionBarePrefixMachine.wide lengthT).times (PermissionBarePrefixMachine.wide lengthT))
def atCount (L a j:ℕ):ℕ:=spot (2*L+1+(L+1)) (L+1) a j
theorem counted (keys:List ℕ) (gs:List (Gate n)) (x z:Basis n) (a j:ℕ)
    (ha:a≤(write gs x z).length) (hj:j≤(write gs x z).length):
    let bs:=write gs x z;let L:=bs.length;let m:=memory bs
    rows 0 m ((ranking keys).rows (fun _:Fin 1=>L)) (atCount L a j)=decide (j=rank (flag keys gs) a):=by
  let bs:=write gs x z;let L:=bs.length;let m:=memory bs;let v:=fun _:Fin 1=>L
  let q:=rows 0 m ((bare (fields keys) flagLimit).rows v)
  have all_:=unwrapped (fields keys) flagLimit gs x z (fun j m=>old _ _ _ _ _ _ m)
  have known (j:ℕ) (lt:j<L):q (L+j:ℕ)=flag keys gs j:=
    (all_ (L+j) (show L+j<L+L from Nat.add_lt_add_left lt L)).trans (collected keys gs x z j)
  have grid:=(PermissionBarePrefixMachine.generated lengthT lengthT v q (flag keys gs) known).2 a ha j hj
  have addr:(PermissionBarePrefixMachine.gridA lengthT lengthT).eval v=2*L+1+(L+1):=by change L+L+1+(L+1)=_;omega
  simp only [addr] at grid;simp only [ranking,Family.rows,rows_append];exact grid
theorem prefixes (keys:List ℕ) (gs:List (Gate n)) (f:Gate n→ℕ) (given:∀g,(decide (tag g∈keys)).toNat=f g) (a:ℕ):
    rank (flag keys gs) a=(((gs.take a).map f).sum):=by
  induction a with
  | zero=>rfl
  | succ a ih=>
    rw [PermissionExposedCompactRank.step,ih];by_cases h:a<gs.length
    · rw [List.take_succ_eq_append_getElem h,List.map_append,List.sum_append]
      simp [flag,h,given]
    · have hi:gs.length≤a:=by omega
      rw [List.take_of_length_le hi,List.take_of_length_le (show gs.length≤a+1 by omega)]
      simp [flag,h]
theorem original_file (keys:List ℕ) (f:Gate n→ℕ) (given:∀g,(decide (tag g∈keys)).toNat=f g):
    ∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃C e:ℕ,PrintsWithin D o g (fun l=>C*(l+1)^e) ∧
      ∀(gs:List (Gate n)) (x z:Basis n) (a j:ℕ),
      let bs:=write gs x z;let L:=bs.length
      a≤L→j≤L→(Fields.bits (g (Fields.word bs)))[atCount L a j]?=some (decide (j=((gs.take a).map f).sum)):=by
  obtain ⟨C,e,run_⟩:=NativeFamilyWindowFile.ordinary (ranking keys) boundary
  refine ⟨_,_,_,C,e,run_,?_⟩;intro gs x z a j;dsimp only;intro ha hj
  let L:=(write gs x z).length
  have ht:atCount L a j<boundary.eval (fun _:Fin 1=>L):=by
    simp only [atCount,spot,Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero,boundary,PermissionBarePrefixMachine.gridA,PermissionBarePrefixMachine.wide,PermissionBarePrefixMachine.unitA,PermissionBarePrefixMachine.base,Term.plus,Term.times_value,Term.eval,Bin.eval,lengthT]
    change a≤L at ha;change j≤L at hj
    have le_:=Nat.mul_le_mul_right (L+1) ha
    rw [Nat.succ_mul L (L+1)];omega
  dsimp only [L] at ht
  rw [NativeFamilyWindowFile.bytes]
  simp only [NativeFamilyWindowFile.cells,List.getElem?_map,List.getElem?_range ht,Option.map_some]
  rw [counted keys gs x z a j ha hj,prefixes keys gs f given]
#print axioms original_file
end Paper7.QuantumGateFlags
