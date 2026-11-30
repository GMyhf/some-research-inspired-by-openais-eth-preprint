import Paper7.NativeFieldChoiceLoop
import Paper7.NativeBinaryCopy

/-! A binary field can select a bounded numerical program parameter
even if that program overwrites the original field. The source itself
computes and fills a protected copy beyond all possible program addresses. -/
namespace Paper7.NativeFieldChoice
open NativeBinary NativeFamilyBounds WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def parameterLimit (N:Term k):Term k:=(NativeFamilyGuard.parameters k).plus N
def addressLimit (F:Family (k+1)) (N live:Term k):Term k:=
  (feeTerm (parameterLimit N) (familyFee F)).plus (live.plus (.constant 1))
def frozenField (F:Family (k+1)) (s N a live:Term k):Term k:=
  (addressLimit F N live).plus (a.plus (s.plus (.constant 1)))
def boundary (F:Family (k+1)) (s N a live:Term k):Term k:=
  (frozenField F s N a live).plus (s.plus (.constant 1))
def code (F:Family (k+1)) (s N a live:Term k):Family k:=
  .seq (copyTemplate (s.plus (.constant 1)) a (frozenField F s N a live))
    (loopT F s N (frozenField F s N a live) (boundary F s N a live))

theorem bounded (F:Family (k+1)) (N live:Term k) (v:Fin k→ℕ) (u:ℕ) (hu:u<N.eval v):
    Inside ((addressLimit F N live).eval v) (F.rows (extend v u)):=by
  have parameters:∀i,extend v u i≤(parameterLimit N).eval v:=by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [extend,Fin.lastCases_last,parameterLimit,Term.plus,Term.eval,Bin.eval]
      omega
    · simp only [extend,Fin.lastCases_castSucc,parameterLimit,Term.plus,Term.eval,Bin.eval]
      exact (NativeFamilyGuard.parameters_bound v j).trans (Nat.le_add_right ..)
  have result_:=family_bound F (extend v u) ((parameterLimit N).eval v) parameters
  apply NativeFamilyMemory.weaken result_
  simp only [addressLimit,Term.plus,Term.eval,Bin.eval,fee_term]
  omega

theorem live_bound (F:Family (k+1)) (N live:Term k) (v:Fin k→ℕ):
    live.eval v<(addressLimit F N live).eval v:=by
  simp only [addressLimit,Term.plus,Term.eval,Bin.eval,fee_term]
  omega

theorem value (F:Family (k+1)) (s N a live:Term k) (v:Fin k→ℕ)
    (x:ℕ) (m:ℤ→Bool) (width:N.eval v≤2^(s.eval v+1)) (chosen:x<N.eval v)
    (input:view m (a.eval v) (s.eval v+1)=(BitStream.low (s.eval v+1) x []).reverse):
    ∀j:ℕ,j<(addressLimit F N live).eval v → rows 0 m ((code F s N a live).rows v) j=
      rows 0 m (F.rows (extend v x)) j:=by
  let K:ℕ:=(addressLimit F N live).eval v
  let A:ℕ:=(frozenField F s N a live).eval v
  let B:ℕ:=(boundary F s N a live).eval v
  have av:A=K+(a.eval v+(s.eval v+1)):=rfl
  have bv:B=A+(s.eval v+1):=rfl
  let start:=rows 0 m (copyRows (s.eval v+1) (a.eval v) A)
  have frozen:view start A (s.eval v+1)=(BitStream.low (s.eval v+1) x []).reverse:=
    (copy_value _ _ _ m (Or.inl (by omega))).trans input
  have old:∀j:ℕ,j<K → start j=m j:=by
    intro j hj
    exact copy_other _ _ _ j m (Or.inl (by omega))
  have loop_:=loop_value F s N (frozenField F s N a live) (boundary F s N a live) v K x start width chosen
    (bounded F N live v) (by omega) (by change A+s.eval v+1≤B+1;omega) frozen
  have same:=NativeFamilyMemory.congr_below K (F.rows (extend v x)) start m (bounded F N live v x chosen) old
  intro j hj
  simp only [code,Family.rows,rows_append,copy_template,Term.plus,Term.eval,Bin.eval]
  exact (loop_ j (by change j≤B;omega)).trans (same j hj)

#print axioms bounded
#print axioms value
end Paper7.NativeFieldChoice
