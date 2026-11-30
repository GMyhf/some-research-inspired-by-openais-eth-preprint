import Paper7.AlgebraPermissionExposedSliceFile

/-! A source program can determine its own output length from its
actual bits. The ordinary tape reader consumes its computed unary
length prefix and exports the entire following finite binary payload. -/
namespace Paper7.NativePhysicalSlots
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionExposedReplySlice

private theorem polyCompose {D E:Decider} {o:Fin D.k} {i:Fin E.k} {f g:Input→Input} {a b c d:ℕ}
    (one:PrintsWithin D o f (fun n=>a*(n+1)^b)) (two:PrintsWithin E i g (fun n=>c*(n+1)^d)):
    ∃A e:ℕ,PrintsWithin (call D o E) (slot o i) (g∘f) (fun n=>A*(n+1)^e):=by
  let P:=fun n=>a*(n+1)^b;let R:=fun n=>c*(n+P n+1)^d
  have fit (x:Input):(f x).1≤x.1+P x.1:=Decoder.size (one x)
  have combine:=compose one two (W:=R) (fun x=>Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (fit x) 1) d))
  have cost:PolyBound (fun n=>P n+1+R n):=by
    unfold R P
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,upper⟩:=cost
  refine ⟨A,e,?_⟩;intro x;obtain ⟨t,ht,rest⟩:=combine x;exact ⟨t,ht.trans (upper x.1),rest⟩

theorem dynamic_file (F:Family k) (hk:k≤252):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
      ∀(v:Fin k→ℕ) (xs:List Bool) (n:ℕ),let m:=rows 0 (memory xs) (F.rows v)
        Head m 0 n → Fields.bits (f (RawFamily.binarySource hk v xs))=view m (n+1) n:=by
  obtain ⟨C,e,clock⟩:=RawFamily.binary_clock F hk
  let P:=RawFamily.binaryFamily F hk C e;let s:=RawFamily.binarySelection F hk C e
  let f:=fun x=>Fields.word (FamilyFile.original P s x)
  obtain ⟨A,d,first⟩:=FamilyFile.files P s
  obtain ⟨E,i,B,r,second⟩:=PermissionExposedReplyPair.ordinary
  obtain ⟨Q,z,run_⟩:=polyCompose first second
  refine ⟨_,_,PermissionExposedReplyPair.result∘f,Q,z,run_,?_⟩
  intro v xs n;dsimp only;intro head
  let x:=RawFamily.binarySource hk v xs;let T:=C*(x.1+1)^e
  let m:=rows 0 (memory xs) (F.rows v);let y:Fin (T+1)→Bool:=fun j=>m j.val
  obtain ⟨t,ht,data,halt⟩:=clock v xs
  have answer:=RawFamily.binary_output F hk C e v xs t ht halt data
  rw [RawFamily.native_memory] at data answer
  have printed:f x=pair x y:=by change Fields.word (FamilyFile.original P s x)=_;rw [answer,Fields.word_bits]
  have high (j:ℕ) (large:T<j):m j=false:=(data j).symm.trans (RawFamily.high_memory F hk (RawFamily.file v xs) t j (lt_of_le_of_lt ht large))
  change Fields.bits (PermissionExposedReplyPair.result (f x))=_
  rw [printed];exact PermissionExposedAnswerPair.read x m T n high head

end Paper7.NativePhysicalSlots
#print axioms Paper7.NativePhysicalSlots.dynamic_file
