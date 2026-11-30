import Paper7.DNNFOriginalPublicRawBlueprint

/-! The same original file is the sole source for both simultaneous
terminal arrays. One gives the real tree event and the other the actual
sorted bag fields and all clause truth rows. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape.BagSource NativeBinary

set_option maxRecDepth 8192

def originalProgram (n pre masks : Term d):=pair structureReader localReader n pre (widthCost n) (localCost n masks)
def middle (n pre : Term d):=structureReader.limit pre (widthCost n)
def tail_ (n pre masks : Term d):=localReader.limit (middle n pre) (localCost n masks)
def eventBase (n pre : Term d):=structureReader.cell pre (widthCost n) 10 0
def tableBase (n pre masks : Term d):=localReader.cell (middle n pre) (localCost n masks) LocalScanner.memoryTape 0

theorem Reader.contained (A : Reader q k) (pre T : Term d) (v : Fin d→ℕ) (i : Fin k) (j : Fin 8) (z : ℕ) (hz:z≤T.eval v):
    (A.cell pre T i j).eval v+z<(A.limit pre T).eval v:=ScatteredInput.in_frame q pre T v i j z hz

theorem Reader.advances (A : Reader q k) (pre T : Term d) (v : Fin d→ℕ) : pre.eval v≤(A.limit pre T).eval v:=ScatteredInput.after_prefix q k 8 pre T v

theorem control_stable (r u k : ℕ) (alpha : Streaming.Alphabet (Option X) 8) (xs : List X) (m : ℤ→Bool) :
    (CounterCode.Fold.Replay.source r u k alpha [] m).register=(CounterCode.Fold.Replay.source r u k alpha xs m).register:=rfl

theorem first_register (xs : List Raw.Input) : structureReader.control=(PrefixFile.originalInput xs).register:=by
  change (PrefixFile.originalInput []).register=(PrefixFile.originalInput xs).register
  rfl
theorem next_register (xs : List Raw.Input) : localReader.control=(LocalScanner.boot xs).register:=by
  change (LocalScanner.boot []).register=(LocalScanner.boot xs).register
  exact control_stable (Raw.bits LocalScanner.capture) (Raw.bits LocalScanner.rawPass) LocalScanner.registerCount Raw.alphabet xs (fun _=>false)

theorem cell_held (M : Machine q k B) (S : Config q k B) (i : Fin k) (j : Fin B) (a b : ℕ) (le:a≤b)
    (stop:M.table.get (MultiTape.code (MultiTape.read (run M S a)))=none) (val : ℤ→Bool) (same:∀z,(run M S a).tape i z j=val z) :
    ∀z,(run M S b).tape i z j=val z:=by
  intro z
  exact (congrArg (fun Y=>Config.tape Y i z j) (ScatteredInput.held M S a b le stop)).trans (same z)

theorem parser_time (n : Term d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (len:n.eval v=originalSize s F w) :
    ∀z,(run PrefixFile.combined (PrefixFile.originalInput (PrefixFile.envelope s F w)) ((widthCost n).eval v)).tape 10 (z:ℕ) 0=Origins.source (postorder s) z:=by
  obtain ⟨t,ht,_,_,_,_,post,halt⟩:=PrefixFile.original_tree s F w
  have h:=cell_held PrefixFile.combined (PrefixFile.originalInput (PrefixFile.envelope s F w)) 10 0 t ((widthCost n).eval v) (ht.trans (first_clock n v s F w len).1) halt (bitsAt (postorder s)) post
  intro z
  exact (h z).trans (by simp only [bitsAt,Int.natCast_nonneg,not_lt.mpr,if_false,Int.toNat_natCast,Origins.source])

set_option maxHeartbeats 900000 in
theorem local_time (n masks : Term d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (len:n.eval v=originalSize s F w) (mask:masks.eval v=2^w) :
    ∀z,(run LocalScanner.machine (LocalScanner.boot (PrefixFile.envelope s F w)) ((localCost n masks).eval v)).tape LocalScanner.memoryTape z 0=LocalTables.complete s F w z:=by
  obtain ⟨u,hu,truth,stop⟩:=LocalScanner.executed s F w
  exact cell_held LocalScanner.machine (LocalScanner.boot (PrefixFile.envelope s F w)) LocalScanner.memoryTape 0 u ((localCost n masks).eval v)
    (hu.trans (second_clock n masks v s F w len mask)) stop (LocalTables.complete s F w) truth

theorem shared (n pre t u : Term d) (v : Fin d→ℕ) (xs : List Raw.Input) (len:n.eval v=xs.length)
    (old : ℤ→Bool) (source_:agree (8*n.eval v) old (memory (bytes xs))) (room:8*n.eval v≤pre.eval v) :
    let mid:=structureReader.limit pre t
    let out:=rows 0 old ((pair structureReader localReader n pre t u).rows v)
    agree (pre.eval v) out old ∧
      (∀z≤t.eval v,out (((structureReader.cell pre t 10 0).eval v+z:ℕ):ℤ)=(run PrefixFile.combined (PrefixFile.originalInput xs) (t.eval v)).tape 10 z 0) ∧
      ∀z≤u.eval v,out (((localReader.cell mid u LocalScanner.memoryTape 0).eval v+z:ℕ):ℤ)=(run LocalScanner.machine (LocalScanner.boot xs) (u.eval v)).tape LocalScanner.memoryTape z 0:=by
  have first:agree (8*xs.length) old (memory (bytes xs)):=by rw [←len];exact source_
  have second:8*xs.length≤pre.eval v:=by rw [←len];exact room
  obtain ⟨keep_,a,b⟩:=paired structureReader localReader n pre t u v xs len old first second
    (PrefixFile.originalInput xs) (LocalScanner.boot xs) (parser xs) (locals xs) (first_register xs) (next_register xs)
  exact ⟨keep_,a 10 0,b LocalScanner.memoryTape 0⟩

set_option maxHeartbeats 800000 in
theorem original_pair (n pre masks : Term d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (old : ℤ→Bool) (len:n.eval v=originalSize s F w) (mask:masks.eval v=2^w)
    (source_:agree (8*n.eval v) old (memory (bytes (PrefixFile.envelope s F w)))) (room:8*n.eval v≤pre.eval v) :
    let out:=rows 0 old ((originalProgram n pre masks).rows v)
    agree (pre.eval v) out old ∧
      (∀z<(postorder s).length,out (((eventBase n pre).eval v+z:ℕ):ℤ)=Origins.source (postorder s) z) ∧
      ∀z≤(localCost n masks).eval v,out (((tableBase n pre masks).eval v+z:ℕ):ℤ)=LocalTables.complete s F w z:=by
  have h:=shared n pre (widthCost n) (localCost n masks) v (PrefixFile.envelope s F w) len old source_ room
  have ord:=parser_time n v s F w len
  have mat:=local_time n masks v s F w len mask
  refine ⟨h.1,?_,?_⟩
  · intro z hz;exact (h.2.1 z (hz.le.trans (first_clock n v s F w len).2)).trans (ord z)
  · intro z hz;exact (h.2.2 z hz).trans (mat z)

theorem event_room (n pre masks : Term d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ)
    (len:n.eval v=originalSize s F w) : (eventBase n pre).eval v+(postorder s).length≤(tail_ n pre masks).eval v:=by
  have bound:=(first_clock n v s F w len).2
  have reach:=structureReader.contained pre (widthCost n) v 10 0 (postorder s).length bound
  have left_:(eventBase n pre).eval v+(postorder s).length<(middle n pre).eval v:=reach
  exact left_.le.trans (localReader.advances (middle n pre) (localCost n masks) v)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.original_pair
