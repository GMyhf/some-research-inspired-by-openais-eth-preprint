import Paper7.QuantumBareGateExecution
import Paper7.PermissionBarePrefixMachine

/-! Materialize the two-wire and denominator-contributing opcodes from
their actual four input bits. The definitions below also preserve
the original byte file for the chronological geometry pass. -/
namespace Paper7.QuantumGateFlags
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateWalk NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages.Preparation ResidueVerdict
def lookup (op d:Term k):List ℕ→Family k
  | []=>put d false
  | a::xs=>.branch op (.constant a) (put d true) (lookup op d xs)
theorem lookup_rows (op d:Term k) (keys:List ℕ) (v:Fin k→ℕ):
    (lookup op d keys).rows v=[gate (d.eval v) (d.eval v) (d.eval v) (fun _ _=>decide (op.eval v∈keys))]:=by
  induction keys with
  | nil=>rfl
  | cons a as ih=>
    change (if op.eval v=a then (put d true).rows v else (lookup op d as).rows v)=_
    by_cases eq:op.eval v=a
    · rw [if_pos eq,decide_eq_true (show op.eval v∈a::as from List.mem_cons.mpr (Or.inl eq))];rfl
    · rw [if_neg eq,ih];simp [List.mem_cons,eq]
def op:Term 7:=.var 4
def at_:Term 7:=((Term.var 0):Term 7).plus (.var 3)
def fields (keys:List ℕ):Family 7:=lookup op at_ keys
def flag (keys:List ℕ) (gs:List (Gate n)) (j:ℕ):Bool:=if h:j<gs.length then decide (tag gs[j]∈keys) else false
theorem written (keys:List ℕ) (L n B j:ℕ) (g:Gate n) (m:ℤ→Bool) (a:ℕ):
    rows 0 m ((fields keys).rows (regs (parameters L n B) j g)) a=if a=L+j then decide (tag g∈keys) else m a:=by
  unfold fields;rw [lookup_rows];change writeRow 0 m (gate (L+j) (L+j) (L+j) (fun _ _=>decide (tag g∈keys))) a=_
  rw [gate_value];by_cases eq:a=L+j
  · subst a;simp
  · rw [if_neg (by omega),if_neg eq]
theorem old (keys:List ℕ) (L n B j:ℕ) (g:Gate n) (m:ℤ→Bool):
    agree L (rows 0 m ((fields keys).rows (regs (parameters L n B) j g))) m:=by
  intro a ha;rw [written,if_neg (by omega)]
theorem collected (keys:List ℕ) (gs:List (Gate n)) (x z:Basis n) (j:ℕ):
    let bs:=write gs x z;let L:=bs.length;let v:=parameters L n n.size;let m:=memory bs
    rows 0 m ((List.range gs.length).flatMap (ideal (fields keys) gs v)) (L+j:ℕ)=flag keys gs j:=by
  let bs:=write gs x z;let L:=bs.length;let v:=parameters L n n.size;let m:=memory bs
  have prefix_ (k:ℕ) (bound:k≤gs.length):
      rows 0 m ((List.range k).flatMap (ideal (fields keys) gs v)) (L+j:ℕ)=if j<k then flag keys gs j else false:=by
    induction k with
    | zero=>
      change memory bs (bs.length+j:ℕ)=false
      exact memory_blank bs _ (Or.inr (by omega))
    | succ k ih=>
      have h:k<gs.length:=by omega
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
      rw [show ideal (fields keys) gs v k=(fields keys).rows (regs v k gs[k]) from dif_pos h,written]
      by_cases eq:j=k
      · subst j;simp [flag,h]
      · rw [if_neg (by omega),ih (by omega)];by_cases lt:j<k <;>simp [lt,show (j<k+1) ↔ j<k by omega]
  dsimp only;have all_:=prefix_ gs.length le_rfl
  by_cases h:j<gs.length
  · exact all_.trans (if_pos h)
  · exact all_.trans (by simp [flag,h])
def doubleKeys:List ℕ:=[7,8,9,10,11]
def denomKeys:List ℕ:=[0,11]
theorem kinds (g:Gate n): (decide (tag g∈doubleKeys)).toNat=count2 g ∧ (decide (tag g∈denomKeys)).toNat=number g:=by
  cases g with
  | single i a=>cases a <;>exact ⟨rfl,rfl⟩
  | double i j h a=>cases a <;>exact ⟨rfl,rfl⟩
#print axioms collected
end Paper7.QuantumGateFlags
