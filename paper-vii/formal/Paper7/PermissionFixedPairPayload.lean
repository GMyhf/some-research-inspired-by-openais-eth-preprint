import Paper7.CircuitLanguageDecoderWitness
import Paper7.CircuitOracleThinHeader

/-! Strip one unary field and preserve every following raw bit. This
second pass also covers an empty manufactured circuit or an empty suffix. -/
namespace Paper7.PermissionFixedPairPayload
open CircuitLanguages CircuitLanguages.Preparation Relativized Counter WordSimulation.MultiTape ReductionLanguages
def skipOnes:Code 0 1:=⟨0,0,fun _ sn=>if sn.present && sn.value then .move ⟨0,.right,Fin.elim0,none⟩ else .stop⟩
theorem step (l t:Word) (A:Word→Bool):
  tick skipOnes (Fields.word (l++true::t)) A ((Tagged.dataAt l.length []).atPC 0)=
    (Tagged.dataAt (l.length+1) []).atPC 0:=by
  simp [tick,skipOnes,Tagged.dataAt,Data.atPC,snapshot,Tagged.at_first,edit,Move.int,Move.code,displacement,emit]
  funext j;exact Fin.elim0 j
theorem through (l t:Word) (A:Word→Bool) (n:ℕ):
    steps skipOnes (Fields.word (l++(List.replicate n true++false::t))) A ((Tagged.dataAt l.length []).atPC 0) n=
      (Tagged.dataAt (l.length+n) []).atPC 0:=by
  induction n generalizing l with
  | zero=>simp [steps]
  | succ n ih=>
    change steps skipOnes (Fields.word (l++true::(List.replicate n true++false::t))) A _ (n+1)=_
    rw [Nat.add_comm n 1,add_steps];simp only [steps,step]
    simpa only [List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1 n] using ih (l++[true])
def strip:=((Piece.ofCode skipOnes).thenDo (.ofCode Tagged.skip)).thenDo (.ofCode (scan some (fun _=>false)))
theorem stripped (n:ℕ) (t:Word):
    Decoder.At (warm strip) (port 0) (Fields.word (Fields.unary n++t)) (Fields.word t) (n+1+1+1+t.length+t.length+4):=by
  let h:=Fields.unary n;let x:=Fields.word (h++t);let A:Word→Bool:=fun _=>false
  let ones:=List.replicate n true
  have first:Runs (.ofCode skipOnes) x A Data.empty (Tagged.dataAt n []) n:=by
    refine ⟨(0:Fin 1),n,le_rfl,?_,?_⟩
    · have empty:Data.empty=Tagged.dataAt 0 []:=by
        change (⟨0,fun _=>0,[]⟩:Data 0)=⟨0,Fin.elim0,[]⟩
        rw [show (fun _:Fin 0=>(0:ℕ))=Fin.elim0 from funext (fun i=>Fin.elim0 i)]
      rw [empty];change steps skipOnes x A ((Tagged.dataAt 0 []).atPC 0) n=_
      simpa [x,h,Fields.unary] using through [] t A n
    · have b:=Tagged.at_first ones t false
      have src:x=Fields.word (ones++false::t):=by simp [x,h,ones,Fields.unary,List.append_assoc]
      have L:ones.length=n:=List.length_replicate
      rw [L,←src] at b;change skipOnes.fetch 0 _=.stop;simp [skipOnes,Tagged.dataAt,Data.atPC,snapshot,b]
  have next:=Tagged.skipped x A n []
  have last:=ThinQuery.copied h t A (Fin.elim0:Fin 0→ℕ) []
  have len:h.length=n+1:=by simp [h,Fields.unary]
  rw [len,List.nil_append] at last
  have joined:=run_join (run_join first next) last
  obtain ⟨u,hu,ok,zero,bytes⟩:=warmed joined
  exact ⟨u,by simpa only using hu,ok,zero,bytes⟩
def flatten:=((Piece.ofCode (Decoder.FieldsPass.code true)).thenDo (.ofCode (Decoder.FieldsPass.code false))).thenDo (.ofCode (scan some (fun _=>false)))
theorem flattened (a q y:Word):
    Decoder.At (warm flatten) (port 10) (Fields.word (Decoder.nested a q y)) (Fields.word (Fields.unary a.length++(a++y)))
      (2*a.length+2+1+(2*q.length+2)+1+y.length+(Fields.unary a.length++(a++y)).length+4):=by
  let x:=Fields.word (Decoder.nested a q y);let l:=Decoder.lead a;let z:=l++Decoder.lead q
  let r:=(WitnessLength.clean 0 0 0 a.length 0 l).reg;let A:Word→Bool:=fun _=>false
  have t:=Decoder.FieldsPass.passed true [] a (Tagged.pairWord q y) [] 0 A
  have first:Runs (.ofCode (Decoder.FieldsPass.code true)) x A Data.empty ⟨l.length,r,l⟩ (2*a.length+2):=by
    simpa [x,Decoder.nested,l,r,Decoder.lead,Tagged.pairWord,List.append_assoc,Data.empty,Decoder.FieldsPass.plus,Decoder.FieldsPass.copied,WitnessLength.clean] using t
  have s:=Decoder.FieldsPass.passed false l q y l a.length A
  have second:Runs (.ofCode (Decoder.FieldsPass.code false)) x A ⟨l.length,r,l⟩ ⟨z.length,r,l⟩ (2*q.length+2):=by
    simpa only [x,Decoder.nested,z,l,r,Decoder.lead,Decoder.FieldsPass.plus,Decoder.FieldsPass.copied,Bool.false_eq_true,if_false,Nat.add_zero,List.append_nil,Tagged.pairWord,List.append_assoc] using s
  have third:=ThinQuery.copied z y A r l
  rw [show Fields.word (z++y)=x by simp only [x,z,l,Decoder.lead,Decoder.nested,Tagged.pairWord,List.append_assoc]] at third
  obtain ⟨u,hu,stop,zero,bytes⟩:=warmed (run_join (run_join first second) third)
  have eq:l++y=Fields.unary a.length++(a++y):=List.append_assoc ..
  rw [eq] at hu bytes
  exact ⟨u,hu,stop,zero,bytes⟩
#print axioms stripped
#print axioms flattened
end Paper7.PermissionFixedPairPayload

