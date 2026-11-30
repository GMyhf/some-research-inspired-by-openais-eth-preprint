import Paper7.AlgebraPermissionExposedAnswerPair
import Paper7.AlgebraPermissionExposedAnswerPrefix
import Paper7.CircuitLanguageCountReduction

/-! A raw parameter-and-payload program returns exactly a chosen
computed output word as a reusable ordinary binary file. All header
work, row execution, copying, terminal tape reads and homing are
included in a polynomial in the original binary input length. -/
namespace Paper7.PermissionExposedSliceFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

private theorem compose_poly {D E:Decider} {o:Fin D.k} {i:Fin E.k} {f g:Input→Input} {a b c d:ℕ}
    (one:PrintsWithin D o f (fun n=>a*(n+1)^b)) (two:PrintsWithin E i g (fun n=>c*(n+1)^d)):
    ∃A e:ℕ,PrintsWithin (call D o E) (slot o i) (g∘f) (fun n=>A*(n+1)^e):=by
  let P:=fun n=>a*(n+1)^b;let R:=fun n=>c*(n+P n+1)^d
  have fit (x:Input):(f x).1≤x.1+P x.1:=Decoder.size (one x)
  have combine:=compose one two (W:=R) (fun x=>Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (fit x) 1) d))
  have cost:PolyBound (fun n=>P n+1+R n):=by
    unfold R P
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,upper⟩:=cost
  refine ⟨A,e,?_⟩;intro x
  obtain ⟨t,ht,rest⟩:=combine x
  exact ⟨t,ht.trans (upper x.1),rest⟩

theorem ordinary (F:Family k) (hk:k≤252) (a w:Term k):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A d:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^d) ∧
      ∀(v:Fin k→ℕ) (xs:List Bool),Fields.bits (f (RawFamily.binarySource hk v xs))=
        view (rows 0 (NativeBinary.memory xs) (F.rows v)) (a.eval v) (w.eval v):=by
  let G:=Family.seq F (PermissionExposedAnswerPrefix.program a w)
  obtain ⟨C,e,clock⟩:=RawFamily.binary_clock G hk
  let P:=RawFamily.binaryFamily G hk C e;let s:=RawFamily.binarySelection G hk C e
  let f:=fun x=>Fields.word (FamilyFile.original P s x)
  obtain ⟨A,d,first_⟩:=FamilyFile.files P s
  obtain ⟨secondD,secondPort,B,r,second⟩:=PermissionExposedReplyPair.ordinary
  obtain ⟨Q,z,trans⟩:=compose_poly first_ second
  refine ⟨_,_,PermissionExposedReplyPair.result∘f,Q,z,trans,?_⟩
  intro v xs
  let x:=RawFamily.binarySource hk v xs;let T:=C*(x.1+1)^e
  let raw:=NativeBinary.memory xs;let before:=rows 0 raw (F.rows v)
  let m:=rows 0 raw (G.rows v);let y:Fin (T+1)→Bool:=fun i=>m i.val
  obtain ⟨t,ht,data,halt⟩:=clock v xs
  have answer:=RawFamily.binary_output G hk C e v xs t ht halt data
  rw [RawFamily.native_memory] at data answer
  have printed:f x=pair x y:=by change Fields.word (FamilyFile.original P s x)=_;rw [answer,Fields.word_bits]
  have high (j:ℕ) (large:T<j):m j=false:=(data j).symm.trans (RawFamily.high_memory G hk (RawFamily.file v xs) t j (lt_of_le_of_lt ht large))
  have masked:=PermissionExposedAnswerPrefix.computed a w v before
  have final_:m=rows 0 before ((PermissionExposedAnswerPrefix.program a w).rows v):=by
    change rows 0 raw (F.rows v++_)=_;rw [rows_append]
  have header:PermissionExposedReplySlice.Head m 0 (w.eval v):=final_ ▸ masked.1
  change Fields.bits (PermissionExposedReplyPair.result (f x))=_
  rw [printed]
  exact (PermissionExposedAnswerPair.read x m T (w.eval v) high header).trans (final_ ▸ masked.2)

#print axioms ordinary
end Paper7.PermissionExposedSliceFile
