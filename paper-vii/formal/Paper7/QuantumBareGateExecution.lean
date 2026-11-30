import Paper7.QuantumGateScan

/-! Execute a fixed, sequential matrix/graph continuation directly
on the original compact circuit, with all gate registers and address
bounds computed by one ordinary binary machine. -/
namespace Paper7.QuantumGateWalk
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes NativeBinary NativeFamilyBounds
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def capacity (F:Family 7) (keep:Term 1):Term 1:=
  (feeTerm (QuantumBare.L.plus (.constant 16)) (familyFee F)).plus ((QuantumBare.L.plus keep).plus (.constant 1))
def bare (F:Family 7) (keep:Term 1):Family 1:=
  let c:=capacity F keep
  QuantumBare.decoded (scan F c.up.up) c
theorem closed (v:Fin k→ℕ) (r N:ℕ) (old:∀i,v i≤N) (bound:r≤N):∀i,extend v r i≤N:=
  by
    intro i;refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [extend,Fin.lastCases_last] using bound
    · simpa only [extend,Fin.lastCases_castSucc] using old j
theorem bounds (gs:List (Gate n)) (x z:Basis n) (j:Fin gs.length) (i:Fin 7):
    let L:=(write gs x z).length;regs (parameters L n n.size) j.val gs[j.val] i≤L+16:=by
  let L:=(write gs x z).length;let g:=gs[j.val]
  have len:=length_ gs x z;change L=3*n+1+gs.length*(4+2*n.size) at len
  have n_ :n≤L:=by omega
  have g_ :gs.length≤L:=by have h:=Nat.mul_le_mul_left gs.length (show 1≤4+2*n.size by omega);rw [Nat.mul_one] at h;omega
  have s_:n.size≤n:=Nat.size_le.mpr Nat.lt_two_pow_self
  have v:∀u,parameters L n n.size u≤L+16:=by intro u;fin_cases u <;>change _≤L+16 <;>first | exact Nat.le_add_right _ _ | exact n_.trans (Nat.le_add_right _ _) | exact s_.trans (n_.trans (Nat.le_add_right _ _))
  have range_:=ranges g;have r0:tag g≤L+16:=by omega
  have r1:left g≤L+16:=by omega
  have r2:right g≤L+16:=by omega
  exact closed _ _ _ (closed _ _ _ (closed _ _ _ (closed _ _ _ v (j.isLt.le.trans (g_.trans (Nat.le_add_right _ _)))) r0) r1) r2 i
theorem unwrapped (F:Family 7) (keep:Term 1) (gs:List (Gate n)) (x z:Basis n)
    (frozen:let L:=(write gs x z).length;∀j:Fin gs.length,∀m:ℤ→Bool,
      agree L (rows 0 m (F.rows (regs (parameters L n n.size) j gs[j.val]))) m):
    let bs:=write gs x z;let v:=fun _:Fin 1=>bs.length;let m:=memory bs
    agree (keep.eval v) (rows 0 m ((bare F keep).rows v))
      (rows 0 m ((List.range gs.length).flatMap (ideal F gs (parameters bs.length n n.size)))):=by
  let bs:=write gs x z;let l:=bs.length;let v:=fun _:Fin 1=>l;let u:=parameters l n n.size
  let c:=capacity F keep;let m:=memory bs
  have dims:extend (extend v n) n.size=u:=by funext i;fin_cases i <;>rfl
  have shift:c.up.up.eval u=c.eval v:=by rw [←dims,Term.lifted,Term.lifted]
  have cv:c.eval v=(familyFee F).eval (l+16)+(l+keep.eval v+1):=by
    change (feeTerm (QuantumBare.L.plus (.constant 16)) (familyFee F)).eval v+_=_
    rw [fee_term];rfl
  have safe (j:Fin gs.length):Inside (c.up.up.eval u) (F.rows (regs u j gs[j.val])):=by
    rw [shift,cv];exact NativeFamilyMemory.weaken (family_bound F _ (l+16) (bounds gs x z j)) (by omega)
  have parsed:=QuantumBare.original (scan F c.up.up) c gs x z
  have run_:=full_scan F c.up.up gs x z u safe frozen rfl (by rw [shift,cv];change l≤_;omega)
  dsimp only;intro j hj;change j<keep.eval v at hj
  have lt:j<c.eval v:=by rw [cv];omega
  have reached:=parsed j lt;rw [dims] at reached
  exact reached.trans (run_ j (shift.symm ▸ lt))
theorem binary_file (F:Family 7) (keep:Term 1):
    ∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin M o f (fun L=>C*(L+1)^e) ∧
    ∀(n:ℕ) (gs:List (Gate n)) (x z:Basis n),
      let bs:=write gs x z;let l:=bs.length;let v:=fun _:Fin 1=>l;let u:=parameters l n n.size
      (∀j:Fin gs.length,∀m:ℤ→Bool,agree l (rows 0 m (F.rows (regs u j gs[j.val]))) m)→
      Fields.bits (f (Fields.word bs))=NativeFamilyWindowFile.cells (rows 0 (memory bs) ((List.range gs.length).flatMap (ideal F gs u))) (keep.eval v):=by
  obtain ⟨C,e,run_⟩:=NativeFamilyWindowFile.ordinary (bare F keep) keep
  refine ⟨_,_,_,C,e,run_,?_⟩;intro n gs x z;dsimp only;intro old
  rw [NativeFamilyWindowFile.bytes];apply List.map_congr_left;intro j hj
  exact unwrapped F keep gs x z old j (List.mem_range.mp hj)
#print axioms binary_file
end Paper7.QuantumGateWalk
