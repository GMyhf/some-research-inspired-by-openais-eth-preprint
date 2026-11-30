import Paper7.GlobalParityBareModulusRequests
import Paper7.CircuitLanguageScratchFiles

/-! An ordinary transducer prints the entire nonadaptive request list in
the actual batch-reader encoding. No request record is emitted when all
sampled moduli fail. The positive branch contains four complete queries. -/
namespace Paper7.GlobalParityModulusMenu
open GlobalParityBareModulusData GlobalParityBareModulusRequests
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionFixedPhysicalMap

def Exec {T:Type} (s f:T→Word) := Computed (fun t=>Fields.word (s t)) (fun t=>Fields.word (f t))

theorem printed {s f:T→Word} (p:Prints s f) : Exec s f := by
  obtain ⟨D,o,g,C,d,clock,ok⟩:=p;exact from_total _ _ D o g C d clock ok

theorem retained {s a:T→Word} (p:Exec s a) : Exec s (fun t=>NativeDfsControl.Files.pair (a t) (s t)) := by
  simpa only [Fields.bits_word] using PermissionFixedPhysicalMap.pack p

theorem both {s a b:T→Word} (p:Exec s a) (q:Exec s b) : Exec s (fun t=>NativeDfsControl.Files.pair (a t) (b t)) := by
  have left:Exec (fun t=>NativeDfsControl.Files.pair (b t) (s t)) a:=PermissionFixedPhysicalMap.compose (printed (snd_ b s)) p
  exact PermissionFixedPhysicalMap.compose (PermissionFixedPhysicalMap.compose (retained q) (retained left)) (printed (trimmed a b s))

theorem append {s a b:T→Word} (p:Exec s a) (q:Exec s b) : Exec s (fun t=>a t++b t) :=
  PermissionFixedPhysicalMap.compose (both p q) (printed (joined a b))

theorem branch {s a yes no:T→Word} (p:Exec s a) (y:Exec s yes) (z:Exec s no) :
    Exec s (fun t=>if (a t).length=0 then yes t else no t) :=
  PermissionFixedPhysicalMap.compose (both p (both y z)) (printed (if_empty_file a yes no))

theorem record {s a:T→Word} (p:Exec s a) : Exec s (fun t=>Scratch.Map.record (a t)) := by
  have quoted:=printed ((substitute a (fun b=>[true,b])).append (constant a [false]))
  exact PermissionFixedPhysicalMap.compose p quoted

def calls (q:Fin 4→Tape c e→Input) (t:Tape c e) : List Input :=
  if gate t then [q 0 t,q 1 t,q 2 t,q 3 t] else []

theorem schedule {c e:ℕ} (q:Fin 4→Tape c e→Input) (comp:∀i,Computed (fun t=>Fields.word (bare t)) (q i)) :
    Exec bare (fun t=>Scratch.Map.records ((calls q t).map Fields.bits)) := by
  let a:=fun (i:Fin 4) (t:Tape c e)=>Fields.bits (q i t)
  have entry (i:Fin 4) : Exec bare (fun t=>Scratch.Map.record (a i t)) := by
    apply record; simpa only [Exec,a,Fields.word_bits] using comp i
  have all_:=append (entry 0) (append (entry 1) (append (entry 2) (entry 3)))
  have plan_:=branch (printed (selected_file c e)) (printed (constant (@bare c e) [])) all_
  obtain ⟨D,o,C,d,run_⟩:=plan_;refine ⟨D,o,C,d,?_⟩;intro t
  have same:(if (modulusWord t).length=0 then [] else Scratch.Map.record (a 0 t)++(Scratch.Map.record (a 1 t)++
    (Scratch.Map.record (a 2 t)++Scratch.Map.record (a 3 t))))=Scratch.Map.records ((calls q t).map Fields.bits) := by
    unfold calls gate modulusWord;cases GlobalParitySelectedFour.pick (words t) <;>
      simp [NormalBarrier.BinaryModulus.RawTape.bits_length,Scratch.Map.records,a]
  change Decoder.At D o (Fields.word (bare t)) (Fields.word (Scratch.Map.records ((calls q t).map Fields.bits))) _
  rw [←same];exact run_ t

theorem call_count (q:Fin 4→Tape c e→Input) (t:Tape c e) : (calls q t).length=if gate t then 4 else 0 := by
  unfold calls;split <;>rfl

#print axioms schedule
end Paper7.GlobalParityModulusMenu
