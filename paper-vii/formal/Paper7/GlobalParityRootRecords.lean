import Paper7.GlobalParityClockRecords

/-! The designated root's binary clock is constrained by the original
negated input gates and the exact source NAND tree, in the order of its
clock digits. All predecessor references below are from that very tree. -/
namespace Paper7.GlobalParityRootRecords
open SharedCircuit TruthCNF TruthComposition GlobalParityTruthRecords BooleanExpressions
variable {I:Type}
def test (xs:List I):Expr I:=BooleanExpressions.all (xs.map (fun x=>Expr.not (.input x)))
def nand (i j:ℕ):Row I:=.binary (fun a b=>!(a && b)) i j
def records:List I→List (Row I)
  | []=>[.constant true]
  | a::xs=>[.input a,nand 0 0]++records xs++[nand (4*xs.length+1) 0,nand 0 0]
theorem compiled (xs:List I) (p:Program (BoolGate I) n):
    let r:=BooleanExpressions.build (test xs) p
    (∀i,(r.old i).val=i.val+4*xs.length+1) ∧ r.output.val=0 ∧
    file (TruthCNF.ofNand r.body)=file (TruthCNF.ofNand p)++records xs:=by
  induction xs generalizing n with
  | nil=>
    refine ⟨fun i=>?_,rfl,rfl⟩;change i.val+1=i.val+4*0+1;omega
  | cons a xs ih=>
    let q:=Program.push (Program.push p (.input a)) (.nand 0 0)
    let t:=BooleanExpressions.build (test xs) q
    obtain ⟨old_,out,rec_⟩:=ih q
    refine ⟨fun i=>?_,rfl,?_⟩
    · change (t.old i.succ.succ).val+1+1=_
      rw [old_];simp only [Fin.val_succ,List.length_cons];omega
    · change file (TruthCNF.ofNand (Program.push (Program.push t.body (.nand (t.old 0) t.output)) (.nand 0 0)))=_
      simp only [TruthCNF.ofNand,TruthCNF.ofNandGate,file,row,t,rec_,old_,out,Fin.val_zero,Nat.zero_add,
        records,q,nand,List.append_assoc,List.cons_append,List.nil_append]
theorem source (r:Fin N) (k:ℕ):
    file (ofExpr (HamiltonianVerifier.rootExpr (E:=I) (k:=k) r)).body=
      records (List.ofFn (fun j:Fin k=>(Sum.inr (r,j):HamiltonianVerifier.Input I N k))) ∧
    (ofExpr (HamiltonianVerifier.rootExpr (E:=I) (k:=k) r)).output.val=0:=by
  let xs:=List.ofFn (fun j:Fin k=>(Sum.inr (r,j):HamiltonianVerifier.Input I N k))
  have eq:HamiltonianVerifier.rootExpr (E:=I) (k:=k) r=test xs:=by simp [HamiltonianVerifier.rootExpr,test,xs,List.map_ofFn,Function.comp_def]
  obtain ⟨_,out,rec_⟩:=compiled xs .empty
  rw [eq];exact ⟨rec_,out⟩
#print axioms source
end Paper7.GlobalParityRootRecords
