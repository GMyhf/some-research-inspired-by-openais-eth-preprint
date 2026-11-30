import Paper7.QuantumGateStepComplete
import Paper7.QuantumChronologicalTensors

/-! The matrix state transported by the physical step is the unfinished
matrix of the actual original chronology, also at every intermediate
date, before each closure of a wire. -/
namespace Paper7.QuantumMatrixHistory
open QuantumCircuit QuantumFrontier QuantumNetwork QuantumGates QuantumSegments QuantumCyclotomic
def matrix (gs:List (Gate n)) (u:Fin n):Matrix2 Word:=gs.foldl (fun A g=>QuantumGateStepBanks.advance g u A) ident
theorem actual (gs:List (Gate n)) (r:ℕ) (F:Form n) (u:Fin n):
    (prepare gs r F).2.mat u=gs.foldl (fun A g=>QuantumGateStepBanks.advance g u A) (F.mat u):=by
  induction gs generalizing r F with
  | nil=>rfl
  | cons g gs ih=>
    cases g with
    | single i s=>
      change (prepare gs r (QuantumNetwork.push F i s)).2.mat u=_
      rw [ih];simp only [List.foldl_cons];congr 1
      by_cases e:u=i
      · subst u;simp [QuantumNetwork.push,QuantumGateStepBanks.advance]
      · simp [QuantumNetwork.push,QuantumGateStepBanks.advance,e,Function.update_of_ne]
    | double i j ne d=>
      change (prepare gs (r+1) (QuantumNetwork.reset F r i j)).2.mat u=_
      rw [ih];simp only [List.foldl_cons];congr 1
      by_cases a:u=j
      · subst u;simp [QuantumNetwork.reset,set2,QuantumGateStepBanks.advance]
      · by_cases b:u=i
        · subst u;simp [QuantumNetwork.reset,set2,QuantumGateStepBanks.advance,a]
        · simp [QuantumNetwork.reset,set2,QuantumGateStepBanks.advance,a,b,Function.update_of_ne]
theorem source (gs:List (Gate n)) (x:Basis n) (u:Fin n):(prepared gs x).2.mat u=matrix gs u:=actual gs 0 (start x) u
theorem tick (gs:List (Gate n)) (p:ℕ) (h:p<gs.length) (u:Fin n):
    matrix (gs.take (p+1)) u=QuantumGateStepBanks.advance gs[p] u (matrix (gs.take p) u):=by
  rw [List.take_succ_eq_append_getElem h,matrix,List.foldl_append];rfl
#print axioms source
end Paper7.QuantumMatrixHistory
