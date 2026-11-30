import Paper7.CircuitLanguageResiduePlacement
import Paper7.WordMultiTapeTableauProgram
import Paper7.WordMultiTapeFormulaFreshMemory
import Paper7.ReductionVerifierModel

/-! Read the real accepting register of the original verifier by running
its forward tableau on a region of mutable Boolean memory. Unused
scratch cells may contain arbitrary previous candidate computations. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueTableau
open WordSimulation.MultiTape UniformTableau BooleanTree CounterCode.Stmt.Emitter Interpreter ReductionLanguages

def resultCell (D : Decider) (n T : Term k):=
  (baseTerm D.q D.k 2 n T (window n T)).plus (.constant D.accept.val)

theorem bit (D : Decider) (n T : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bits : Fin (n.eval v)→Bool)
    (inputs : ∀i : Fin (n.eval v),m i.val=bits i) :
    rows 0 m ((program D.machine D.control n T).rows v) ((resultCell D n T).eval v)=
      (WordSimulation.MultiTape.run D.machine (D.initial ⟨n.eval v,bits⟩) (T.eval v)).register D.accept:=by
  let S:=WordSimulation.MultiTape.initial (binaryStart D.control D.k (n.eval v)) bits
  let w:=(window n T).eval v
  let c:=source D.machine D.control n T
  let scratch_:=scratch D.q D.k n T
  let ref_:=model D.machine S (-(T.eval v:ℤ)) bits w
  have ok:=source_checked D.machine D.control n T v bits
  have length:=ends_at D.machine D.control n T v
  have order : (c.tasks v).map Assignment.dst=List.range' (n.eval v) (c.tasks v).length:=by rw [all_length];exact all_ranges ..
  have data : agree (n.eval v) m ref_:=by
    intro j lo;let i:Fin (n.eval v):=⟨j,lo⟩
    exact (inputs i).trans (indexed D.machine S _ bits w (.inl i)).symm
  have real:=fresh_memory c v scratch_ m ref_ (n.eval v) order (fun a h=>(ok a h).1) (fun a h=>(ok a h).2) data length.le
  let reg_ : Col D.q D.k 2 w:=.inl D.accept
  let addr:=loc (rowBase (n.eval v) (T.eval v) D.q D.k 2 w) w reg_
  have in_ : addr<(scratch D.q D.k n T).eval v:=by
    simp only [scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count]
    exact col_lt ..
  have addr_eq : (resultCell D n T).eval v=addr:=by
    simp only [resultCell,Term.plus,Term.eval,Bin.eval,base_value];rfl
  rw [addr_eq]
  exact (real addr (in_.trans_eq length.symm)).trans (col_model D.machine S _ bits w (T.eval v) reg_)

theorem shifted (D : Decider) (base n T : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (bits : Fin (n.eval v)→Bool)
    (inputs : ∀i : Fin (n.eval v),m (base.eval v+i:ℕ)=bits i) :
    let F:=ResiduePlacement.shift (program D.machine D.control n T) base
    let final_:=rows 0 m (F.rows v)
    final_ (base.eval v+(resultCell D n T).eval v:ℕ)=
      (WordSimulation.MultiTape.run D.machine (D.initial ⟨n.eval v,bits⟩) (T.eval v)).register D.accept ∧
      ∀i : ℕ,i<base.eval v→final_ i=m i:=by
  have use:=ResiduePlacement.computed (program D.machine D.control n T) base v m
  refine ⟨(use.1 _).trans (bit D n T v _ bits ?_),use.2⟩
  intro i;simpa [ResiduePlacement.suffix] using inputs i

end Paper7.CircuitLanguages.Preparation.ResidueTableau
#print axioms Paper7.CircuitLanguages.Preparation.ResidueTableau.shifted
