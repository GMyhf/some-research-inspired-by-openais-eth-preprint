import Paper7.RawFamilyGenerated

/-! A fixed ordinary machine executes a fixed row family from the one
actual finite parameter/payload file. All heads and all work tapes
start at zero; no parameter heads or logical memory are supplied. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
open Interpreter RecordSource
open DNNF.OrdinaryTree.SparseOrder.SourceTape DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource

def machine (F : Family k) (hk : k≤252):=
  Fold.Replay.evaluator (bits (firstScan F)) (bits (secondScan F)) (alphabet hk) (firstScan F) (secondScan F)
def boot (F : Family k) (hk : k≤252) (xs : List (Token k)):=
  Fold.Replay.source (bits (firstScan F)) (bits (secondScan F)) (registerCount F) (alphabet hk) xs (fun _=>false)
def memory (F : Family k):=(Physical.Producer.rear (registerCount F+1)).slot 3
def totalFee (F : Family k):Fee:=.add (.add (.mul (.fixed 17) (generationFee F)) .input) (.fixed 19)

theorem line_bound (rs : List Row):(lines rs).length≤2*(Compare.file rs).length:=by
  have visits:=(size_cost (rs.flatMap gate)).2
  have ex:=Flat.accesses rs
  change (rs.flatMap gate).flatMap instructions=(lines rs).map Guarded.Cmd.plain at ex
  rw [ex,List.length_map] at visits
  exact visits

theorem executed (F : Family k) (hk : k≤252) (v : Fin k→ℕ) (xs : List Bool):
    ∃t,t≤(totalFee F).eval (file v xs).length ∧
      let R:=run (machine F hk) (boot F hk (file v xs)) t
      (∀z,R.tape (memory F) z 0=rows 0 (input xs) (F.rows v) z) ∧
      (machine F hk).table.get (MultiTape.code (MultiTape.read R))=none:=by
  obtain ⟨p,q,mid,last,bill,one,two,bytes⟩:=generated F v xs
  have firstSize:=one.output_length
  have lastSize:=two.output_length
  change _ ∧ mid.out.length≤0+p at firstSize
  rw [bytes] at lastSize
  have linesSmall:=line_bound (resultRows F v xs)
  obtain ⟨t,ht,data,stop⟩:=Fold.Replay.row_run (bits (firstScan F)) (bits (secondScan F))
    (alphabet hk) (firstScan F) (secondScan F) (fit _) (fit _)
    (file v xs) (fun _=>false) (resultRows F v xs) one two bytes
  refine ⟨t,?_,?_,stop⟩
  · simp only [totalFee,Fee.eval]
    omega
  · intro z
    have same:rows 0 (fun _=>false) (resultRows F v xs)=rows 0 (input xs) (F.rows v):=by
      unfold resultRows
      rw [Flat.rows_append,Raw.seed_input]
    exact (data z).trans (congrFun same z)

theorem physical (F : Family k) (hk : k≤252):∃C e : ℕ,
    ∀(v : Fin k→ℕ) (xs : List Bool),∃t,t≤C*((file v xs).length+1)^e ∧
      let R:=run (machine F hk) (boot F hk (file v xs)) t
      (∀z,R.tape (memory F) z 0=rows 0 (input xs) (F.rows v) z) ∧
      (machine F hk).table.get (MultiTape.code (MultiTape.read R))=none:=by
  obtain ⟨C,e,poly⟩:=(totalFee F).polynomial
  refine ⟨C,e,?_⟩;intro v xs
  obtain ⟨t,ht,mem,stop⟩:=executed F hk v xs
  exact ⟨t,ht.trans (poly (file v xs).length),mem,stop⟩

#print axioms physical
end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.RawFamily
