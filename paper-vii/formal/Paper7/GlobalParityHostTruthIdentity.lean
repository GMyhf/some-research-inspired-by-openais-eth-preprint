import Paper7.GlobalParityHostTruthFile

/-! The ordinary numerical truth-clause stream has exactly the
original host base-verifier variables, in the declared input/clock/gate
address space. The terminal unit names the actual last gate. -/
namespace Paper7.GlobalParityHostTruthIdentity
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks
open GlobalParityGateBlocks GlobalParityClauseBlocks GlobalParityTruthRecords GlobalParityTruthClauses
open GlobalParityHostTruthFile GlobalParityPublicArcNames PermanentEncoding HCSwitch DefinitionalCNF GraphEdgeLists
def C (d k:ℕ):=LinearHamiltonian.compile (k:=k) (src (loopless (d+1))) (dst (loopless _)) (out (loopless _)) (incoming (loopless _)) 0 (all (loopless _))
abbrev Names (d k:ℕ):=HamiltonianVerifier.Input (Edge (loopless (d+1))) (d+1) k⊕Fin (C d k).length
def id_ (d k:ℕ):Names d k≃Fin ((d+1)*d+(d+1)*k+(C d k).length):=all_ (input d k) _
def F (d k:ℕ):CNF (Names d k):=TruthCNF.withOutput (C d k).body (C d k).output
def shape (D K:Term d):=full (numInputs D K) (GlobalParityHostVerifier.program D K)
theorem composed (f:A→B) (g:B→C') (fml:CNF A):rename g (rename f fml)=rename (g∘f) fml:=by
  simp [rename,List.map_map,Function.comp_def]
theorem original (m:ℕ→Bool) (D K:Term u) (v:Fin u→ℕ) (dimension:D.eval v=d+1):
    (shape D K).denote (clauseValue m) v=rename (fun x=>(id_ d (K.eval v) x).val) (F d (K.eval v)):=by
  let w:=K.eval v;let t:=C d w;let ns:=(d+1)*d+(d+1)*w;let h:=input d w
  have body:(GlobalParityHostVerifier.program D K).denote val_ v=(file t.body).map (mapped (fun x=>(h x).val)):=
    GlobalParityHostVerifier.original D K v dimension
  have out:t.output.val=0:=rfl
  have one:=GlobalParityTruthClauses.original t.body t.output
  let z:=fun x:Names d w=>(id_ d w x).val
  have target: z=key ns∘replace (fun x=>(h x).val)∘address t.length:=by
    funext x;cases x with | inl a=>rfl | inr i=>exact gate h i
  change (full _ _).denote _ v=rename z (TruthCNF.withOutput t.body t.output)
  rw [full_,num_ D K v dimension,body,List.length_map,size,map_,target,←composed (replace (fun x=>(h x).val)∘address t.length) (key ns),←composed (address t.length) (replace (fun x=>(h x).val)),one]
  simp only [rename,List.map_append,List.map_cons,List.map_nil,replace,key,Sum.map_inr,Sum.elim_inr,id_eq,previous,out,Nat.sub_zero]
  rfl
#print axioms original
end Paper7.GlobalParityHostTruthIdentity

