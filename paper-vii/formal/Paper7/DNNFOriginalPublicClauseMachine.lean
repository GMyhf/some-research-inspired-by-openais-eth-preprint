import Paper7.DNNFOriginalPublicClausePaired
import Paper7.DNNFOriginalPublicClausePrice
import Paper7.DNNFOriginalPublicLocalModels

/-! A single ordinary machine begins at zero heads with one original
width-prefixed bit file and blank computational memory. It discovers
all source rows and produces the entire physical local truth table.
Printing, rewinding and gate evaluation are charged. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt Call LocalTables ClauseScan BagScan Interpreter

def registerCount:=4+K+1
def machine:=Fold.Replay.evaluator (Raw.bits capture) (Raw.bits rawPass) Raw.alphabet capture rawPass
def boot (xs : List Raw.Input):=Fold.Replay.source (Raw.bits capture) (Raw.bits rawPass) registerCount Raw.alphabet xs (fun _=>false)
def memoryTape:=(RecordSource.Physical.Producer.rear (registerCount+1)).slot 3

theorem schedule_memory (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    rows 0 (fun _=>false) (schedule s F w)=complete s F w:=by
  unfold schedule allLocal
  rw [Flat.rows_append,Raw.seed_input,Flat.rows_append]
  rfl

theorem line_limit (rs : List Row) : (lines rs).length≤2*(Compare.file rs).length:=by
  have visits:=(RecordSource.size_cost (rs.flatMap RecordSource.gate)).2
  have ex:=Flat.accesses rs
  change (rs.flatMap RecordSource.gate).flatMap RecordSource.instructions=(lines rs).map Guarded.Cmd.plain at ex
  rw [ex,List.length_map] at visits;exact visits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem executed (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) :
    let a:=addressWidth m
    let L:=inputLength s F
    ∃t,t≤totalCost L a w ∧ let R:=run machine (boot (Raw.file a w (bitsOf s F))) t
      (∀z,R.tape memoryTape z 0=complete s F w z) ∧ machine.table.get (MultiTape.code (MultiTape.read R))=none:=by
  let a:=addressWidth m
  let xs:=bitsOf s F
  let L:=inputLength s F
  let rs:=schedule s F w
  obtain ⟨p,hp,first_⟩:=raw_measure a w xs
  obtain ⟨q,hq,second_⟩:=raw_generate s F w
  have inputSize : (Raw.file a w xs).length=a+w+L:=by simp only [Raw.file,List.length_append,List.length_replicate,List.length_map];rfl
  have one:=first_.output_length
  have two:=second_.output_length
  change _ ∧ (Compare.file (Raw.seeds 0 xs)).length≤0+p at one
  change _ ∧ (Compare.file rs).length≤(Compare.file (Raw.seeds 0 xs)).length+q at two
  have visits:=line_limit rs
  obtain ⟨t,ht,mem,stop⟩:=Fold.Replay.row_run (Raw.bits capture) (Raw.bits rawPass) Raw.alphabet capture rawPass (Raw.fit capture) (Raw.fit rawPass)
    (Raw.file a w xs) (fun _=>false) rs first_ second_ rfl
  rw [inputSize] at ht
  change p≤firstCost L a w at hp
  change q≤nextCost L a w at hq
  have result_ : t≤totalCost L a w:=by
    have left_:=one.2;have right_:=two.2;unfold totalCost;omega
  refine ⟨t,result_,?_,stop⟩
  intro z
  exact (mem z).trans (congrFun (schedule_memory s F w) z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem original_file : ∃C d : ℕ,∀{m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),
    s.asTree.connected→s.asTree.primal F→(∀i,(s.asTree.atBag i).card≤w)→
    let a:=addressWidth m
    let L:=inputLength s F
    ∃t,t≤C*(box L a w+1)^d ∧ let R:=run machine (boot (Raw.file a w (bitsOf s F))) t
      (∀k : Fin (paths s).length,∀r : Fin (2^w),∀bag,bagAt s ((paths s).get k)=some bag →
        R.tape memoryTape (outAddr s F w k.val r.val) 0=F.all (requirement s k (valuation (nameList bag) w r.val))) ∧
      (∀z : Fin m→Bool,(∀k : Fin (paths s).length,∀bag,bagAt s ((paths s).get k)=some bag →
        R.tape memoryTape (outAddr s F w k.val (modelRow bag w z).val) 0=true) ↔ Holds F z) ∧ machine.table.get (MultiTape.code (MultiTape.read R))=none:=by
  obtain ⟨C,d,bound⟩:=uniform_cost
  refine ⟨C,d,?_⟩;intro m s F w conn primal fits
  obtain ⟨t,ht,mem,stop⟩:=executed s F w
  refine ⟨t,ht.trans (bound ..),?_,?_,stop⟩
  · intro k r bag hit;exact (mem _).trans ((local_values s F w conn primal fits).2 k r bag hit)
  · intro z
    have target:=original_models s F w conn primal fits z
    exact Iff.trans (forall_congr' (fun k=>forall_congr' (fun bag=>imp_congr_right (fun _=>by rw [mem])))) target

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.LocalScanner.original_file
