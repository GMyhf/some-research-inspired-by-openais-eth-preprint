import Paper7.PermissionFixedProgramOutput

/-! The selected response of the uniformly executed compact description.
All parameters describe the same layout for all programs of a given size. -/
namespace Paper7.PermissionFixedProgramMachine
open SharedCircuit UniversalCodec PermissionFixedOpcodeTable PermissionFixedGateStep PermissionFixedProgramRun
  PermissionFixedProgramOutput PermissionFixedProgramBytes WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Interpreter Flat BooleanTree NativeBinary CircuitLanguages.Preparation
def beforeLast (S B:Term d):Family d:=.seq (program S B) (table S B)
def kernel (S B:Term d):Family d:=.seq (beforeLast S B) (lastStep S B)
theorem executed (S B:Term d) (v:Fin d→ℕ) (s:ℕ) (hs:S.eval v=s) (hb:B.eval v=width s)
    (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):
    rows 0 (memory (actual p o x)) ((kernel S B).rows v) (R s (width s)+s:ℕ)=p.run (BoolGate.interpret x) o:=by
  subst s
  let s:=S.eval v;let b:=width s;let m:=memory (actual p o x)
  let bank:=rows 0 m ((program S B).rows v)
  have prepared:=PermissionFixedOpcodeTable.computed S B v m
  dsimp only at prepared;rw [hb] at prepared
  let desc:=fun i=>FiniteThreshold.number (UniversalOutput.description p o i)
  have flags:∀i≤s,∀j<size s,bank (start s b+i*size s+j:ℕ)=decide (desc i=j):=by
    intro i hi j hj
    have rec_:=real_rows p o x ⟨i,by omega⟩
    exact (prepared.2 i hi j hj).trans (congrArg (fun t=>decide (t=j)) rec_)
  have dat:∀i:Fin s,bank (D s b+i.val:ℕ)=x i:=by
    intro i;have safe:D s b+i.val<start s b:=by dsimp [D,start];have:=i.isLt;omega
    exact (prepared.1 _ safe).trans (input_ ..)
  have regs_:=prefix_ S B v s rfl b hb bank x desc flags dat p le_rfl (by
    intro i hi;unfold desc UniversalOutput.description;rw [if_neg (by omega:i≠s)])
  let out:=rows 0 bank (segment S B v s)
  have terminal:desc s=o.val:=by
    change FiniteThreshold.number (UniversalOutput.description p o (S.eval v))=o.val
    rw [UniversalOutput.description,if_pos rfl,FiniteThreshold.number_digits _ _ (UniversalOutput.index_bound o)]
  have bit_:∀j:Fin s,out (start s b+s*size s+j.val:ℕ)=decide (o=j):=by
    intro j
    have safe:start s b+s*size s+j.val<R s b:=by unfold R;rw [Nat.succ_mul];have:=j.isLt;unfold size;omega
    rw [show out (start s b+s*size s+j.val:ℕ)=bank (start s b+s*size s+j.val:ℕ) from regs_.1 _ safe,flags s le_rfl j.val (by have:=j.isLt;unfold size;omega),terminal]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,Fin.ext_iff])
  have final_:=selected S B v out o (p.run (BoolGate.interpret x)) (by rw [hb];exact bit_) (by rw [hb];exact regs_.2)
  rw [hb] at final_
  change rows 0 m (((program S B).rows v++(segment S B v s))++(lastStep S B).rows v) _=_
  rw [rows_append,rows_append];exact final_

#print axioms executed
end Paper7.PermissionFixedProgramMachine
