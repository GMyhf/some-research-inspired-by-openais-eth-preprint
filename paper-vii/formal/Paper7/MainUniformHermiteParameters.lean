import Paper7.MainScalarSource
import Paper7.NativeHermiteMeshFile
import Paper7.NativePublicBinaryFiles
import Paper7.AlgebraPermissionExposedParameterField
import Paper7.CircuitBlocksDeployedReversal
import Paper7.NativeDfsPolynomialBatch

/-! Four ordinary parameters select a coefficient of the original MAIN
origin row. The positive integer nodes and their common multiplicity
are generated from the parameters themselves. -/
noncomputable section
namespace Paper7.MainUniform.Hermite
open NativeDfsControl NativeDfsControl.Files NativeBinary HermiteEmitter NativeHermiteMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open FinitePrecision (Word)

structure Query where
  Q : ℕ
  J : ℕ
  i : Fin Q
  j : Fin J

def header (q:Query):Files.Word:=pair (tally q.Q) (pair (tally q.J) (pair (tally q.i.val) (tally q.j.val)))
def node (t:ℕ):ℤ:=(t+1:ℕ)
def mult (q:Query) (_:ℕ):ℕ:=q.J
def dims (q:Query):Fin 6→ℕ:=Coefficients.args q.Q q.J q.i.val q.J q.j.val q.Q
def width (q:Query):ℕ:=outputWidth q.Q q.J q.Q*q.J
def denPair (q:Query):ℤ×ℤ:=emit (atFin q.Q node) (atFin q.Q (mult q)) q.i q.j.val
def answer (q:Query):Files.Word:=
  encode (width q) ((denPair q).1:Word (width q))++encode (width q) ((denPair q).2:Word (width q))

theorem fields (j:Fin 6):Prints header (fun q=>tally (dims q j)):=by
  fin_cases j
  · exact (copy header).first
  · exact (copy header).second.first
  · exact (copy header).second.second.first
  · exact (copy header).second.first
  · exact (copy header).second.second.second
  · exact (copy header).first

theorem width_:Prints header (fun q=>tally (width q)):=by
  exact (term header (by decide:6≤252) dims fields Coefficients.precision).congr (fun q=>congrArg tally (Coefficients.precision_value ..))

theorem room (q:Query):q.Q<2^width q:=by
  have h:=Mesh.enough_bits q.Q q.Q q.J q.J ((Nat.zero_le _).trans_lt q.j.isLt)
  exact h.trans Nat.lt_two_pow_self

theorem little {α:Type} (s:α→Files.Word) (w n:α→ℕ) (fit:∀p,n p<2^w p)
    (size_:Prints s (fun p=>tally (w p))) (val_:Prints s (fun p=>tally (n p))):
    Prints s (fun p=>encode (w p) ((n p:ℕ):Word (w p))):=by
  have f:=NativePublicNumbers.binary_from s w n fit size_ val_
  apply (f.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex (fun p=>CircuitEncoding.Code.field (w p) (n p)))).congr
  intro p
  simp only [Function.comp_apply,PermissionExposedParameterField.field_reverse _ _ (fit p),List.reverse_reverse,encode_cast]

theorem preamble:Prints header (fun q=>encode (width q) 0++encode (width q) 1):=by
  have Qpos:∀q:Query,0<q.Q:=fun q=>(Nat.zero_le _).trans_lt q.i.isLt
  have z:=little header width (fun _=>0) (fun q=>Nat.two_pow_pos (width q)) width_ (constant _ [])
  have u:=little header width (fun _=>1) (fun q=>lt_of_le_of_lt (Qpos q) (room q)) width_ (constant _ [true])
  exact (z.append u).congr (fun _=>by simp only [Nat.cast_zero,Nat.cast_one])

theorem bank:Computes header (fun q=>words (width q) q.Q q.J node (mult q)):=by
  let W:=fun q:Query=>width q
  have pq:=fields 0
  have pj:=fields 1
  change Prints header (fun q=>tally q.Q) at pq
  change Prints header (fun q=>tally q.J) at pj
  let indices:=fun q:Σq:Query,Fin q.Q=>pair (header q.1) (tally q.2.val)
  have hw:Prints indices (fun q=>tally (W q.1)):=(copy indices).first.then_ (width_.reindex Sigma.fst)
  have idx:Prints indices (fun q=>tally q.2.val):=(copy indices).second
  have element:=little indices (fun q=>W q.1) (fun q=>q.2.val+1) (fun q=>lt_of_le_of_lt (Nat.succ_le_of_lt q.2.isLt) (room q.1)) hw idx.successor
  have nodes:=Computes.batch header Query.Q (fun q i=>encode (W q) (node i:Word (W q)))
    (fun q=>(Nat.zero_le _).trans_lt q.i.isLt) (element.computes.congr (fun _=>by simp [node]))
  have listed:=((copy header).both pq).computes.then_ nodes
  have area:Prints header (fun q=>tally (q.Q*q.J)):=by
    apply (term header (by decide:6≤252) dims fields ((Term.var 0).times (.var 1))).congr
    intro q;rw [Term.times_value];rfl
  let flags:=fun q:Σq:Query,Fin (q.Q*q.J)=>pair (header q.1) (tally q.2.val)
  have widths:Prints flags (fun q=>tally (W q.1)):=(copy flags).first.then_ (width_.reindex Sigma.fst)
  have one:=little flags (fun q=>W q.1) (fun _=>1) (fun q=>(Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt q.1.i.isLt)).trans_lt (room q.1))
    widths (constant flags [true])
  have flagList:=Computes.batch header (fun q=>q.Q*q.J) (fun q _=>encode (W q) 1)
    (fun q=>Nat.mul_pos ((Nat.zero_le _).trans_lt q.i.isLt) ((Nat.zero_le _).trans_lt q.j.isLt))
    (one.computes.congr (fun _=>by simp only [Nat.cast_one]))
  have allFlags:=((copy header).both area).computes.then_ flagList
  apply ((preamble.computes.append listed).append allFlags).congr;intro q
  rw [Mesh.word_parts (width q) q.Q q.J node (mult q) (fun _ _=>le_rfl)]
  apply congrArg₂ List.append
  · rfl
  change NativeMoment.blocks (q.Q*q.J) (fun _=>encode (width q) 1)=_
  rw [Mesh.blocks_grid]
  apply Mesh.blocks_ext;intro i _
  apply Mesh.blocks_ext;intro j hj
  simp only [mult,if_pos hj,Int.cast_one]

end Paper7.MainUniform.Hermite
#print axioms Paper7.MainUniform.Hermite.width_
#print axioms Paper7.MainUniform.Hermite.bank
