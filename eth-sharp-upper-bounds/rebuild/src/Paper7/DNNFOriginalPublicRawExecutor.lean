import Paper7.DNNFOriginalPublicRawFamily

/-! A fixed ordinary machine computes every row of any fixed public
template from only the original finite symbol file and blank work.
No measured dimensions or prepared logical memory are input. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode Stmt Emitter Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan
set_option maxRecDepth 8192

def rawMachine (A : Family 5):=Fold.Replay.evaluator (Raw.bits (initialScan A)) (Raw.bits (finalScan A)) Raw.alphabet (initialScan A) (finalScan A)
def rawBoot (A : Family 5) (xs : List Raw.Input):=Fold.Replay.source (Raw.bits (initialScan A)) (Raw.bits (finalScan A)) (rawCount A) Raw.alphabet xs (fun _=>false)
def rawMemory (A : Family 5):=(RecordSource.Physical.Producer.rear (rawCount A+1)).slot 3
def rawOut (A : Family 5) (xs : List Raw.Input) (t : ℕ):ℤ→Bool:=
  fun z=>(run (rawMachine A) (rawBoot A xs) t).tape (rawMemory A) z 0
def rawStopped (A : Family 5) (xs : List Raw.Input) (t : ℕ):=
  (rawMachine A).table.get (MultiTape.code (MultiTape.read (run (rawMachine A) (rawBoot A xs) t)))=none

def originalFee (A : Family 5):Fee:=.add bill (.add (.mul (.fixed 68) .input) (.mul (.fixed 17) A.recordPrinter.fee))

theorem raw_execute (A : Family 5):∃C e : ℕ,∀{m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),
    let xs:=PrefixFile.envelope s F w
    ∃t,t≤C*(originalSize s F w+2^w+1)^e ∧ rawStopped A xs t ∧
      rawOut A xs t=rows 0 (SourceTape.input (bitsOf s F)) (A.rows (extracted s F w)):=by
  obtain ⟨C,e,poly⟩:=(originalFee A).polynomial
  refine ⟨C*2^e,e,?_⟩
  intro m s F w
  let a:=addressWidth m
  let L:=inputLength s F
  let N:=box L a w
  let xs:=PrefixFile.envelope s F w
  let rs:=outputRows A s F w
  obtain ⟨p,q,middle,last,price,one,two,output⟩:=generated A s F w
  have line_:=line_limit rs
  have bound1:=one.output_length
  have bound2:=two.output_length
  change _ ∧ middle.out.length≤0+p at bound1
  rw [output] at bound2
  change _ ∧ (Compare.file rs).length≤middle.out.length+q at bound2
  obtain ⟨t,ht,data,stop⟩:=Fold.Replay.row_run (Raw.bits (initialScan A)) (Raw.bits (finalScan A))
    Raw.alphabet (initialScan A) (finalScan A) (Raw.fit _) (Raw.fit _) xs (fun _=>false) rs one two output
  have len:xs.length=a+w+L:=by simp only [xs,PrefixFile.envelope,Raw.file,List.length_append,List.length_map,List.length_replicate];rfl
  have lim:a+w+L≤N:=by have :=box_sum L a w;omega
  have fee:t≤(originalFee A).eval N:=by
    have old:=bill_covers L a w
    change totalCost L a w≤bill.eval N at old
    change p+q≤firstCost L a w+nextCost L a w+4*(a+w+L)+A.recordPrinter.fee.eval N at price
    rw [len] at ht
    simp only [originalFee,Fee.eval]
    unfold totalCost at old
    omega
  have source:N=originalSize s F w+2^w+1:=by change L+a+w+2^w+1=_;rw [size_eq]
  have positive:0<N:=Nat.zero_lt_succ _
  have capped:t≤(C*2^e)*N^e:=by
    calc
      t≤C*(N+1)^e:=fee.trans (poly N)
      _≤C*(2*N)^e:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _=(C*2^e)*N^e:=by rw [Nat.mul_pow,Nat.mul_assoc]
  refine ⟨t,capped.trans_eq (by rw [source]),stop,?_⟩
  change (fun z=>(run (rawMachine A) (rawBoot A xs) t).tape (rawMemory A) z 0)=_
  rw [show (fun z=>(run (rawMachine A) (rawBoot A xs) t).tape (rawMemory A) z 0)=rows 0 (fun _=>false) rs from funext data]
  change rows _ _ (Raw.seeds 0 _++A.rows _)=_
  rw [Flat.rows_append,Raw.seed_input]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.raw_execute
