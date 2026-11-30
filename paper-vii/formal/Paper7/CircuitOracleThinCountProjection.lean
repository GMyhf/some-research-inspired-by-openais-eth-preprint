import Paper7.CircuitLanguagePairSplit
import Paper7.CircuitOracleThinWidthSource

/-! Extract the original payload from the count packet on its real
source tape, before the clock zeros. The outer type tag costs an
ordinary move. Every payload bit is copied and the output rewound. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.ThinCount
open WordSimulation.MultiTape Preparation PairSplit

def skipTag : Code 1 2 := ⟨0,1,fun i _=>if i=0 then .move ⟨1,.right,fun _=>.stay,none⟩ else .stop⟩
def projection := (Piece.ofCode skipTag).thenDo (.ofCode PairSplit.code)
def packetWord (z tail : Word) := true::Tagged.pairWord z tail

theorem projected (z tail : Word) (A : Word→Bool) :
    let q:=Fields.word (packetWord z tail)
    ∃d : Data 1,Runs projection q A Data.empty d (2*z.length+4) ∧ d.word=z := by
  let q:=Fields.word (packetWord z tail)
  let d : Data 1:=⟨1,fun _=>0,[]⟩
  have skip : Runs (.ofCode skipTag) q A Data.empty d 1 := by
    exact ⟨(1:Fin 2),1,le_rfl,rfl,rfl⟩
  let l:=([true]:Word)
  let seen:=l++Fields.unary z.length
  have H:=PairSplit.header l (z++tail) A z.length 0
  have C:=PairSplit.copy_word seen z tail [] A
  have pos : seen.length=1+z.length+1 := by simp [seen,l,Fields.unary];omega
  have first : steps PairSplit.code q A (d.atPC 0) (z.length+1)=PairSplit.config 1 seen.length z.length [] := by
    rw [pos]
    simpa only [q,d,l,packetWord,Tagged.pairWord,Fields.unary,List.length_append,List.length_replicate,List.length_singleton,List.append_assoc,
      List.singleton_append,Nat.zero_add] using H
  have second : steps PairSplit.code q A (PairSplit.config 1 seen.length z.length []) z.length=
      PairSplit.config 1 (seen.length+z.length) 0 z := by
    simpa only [q,seen,l,packetWord,Tagged.pairWord,List.append_assoc,List.singleton_append,List.nil_append] using C
  let stop_ : Data 1:=⟨((seen.length+z.length:ℕ):ℤ),fun _=>0,z⟩
  have real : Runs (.ofCode PairSplit.code) q A d stop_ (2*z.length+2) := by
    refine ⟨(2:Fin 4),z.length+1+z.length+1,by omega,?_,rfl⟩
    change steps PairSplit.code q A (d.atPC 0) (z.length+1+z.length+1)=stop_.atPC 2
    rw [add_steps,add_steps,first,second]
    exact PairSplit.good q A z (seen.length+z.length)
  exact ⟨_,run_more (run_join skip real) (by omega),rfl⟩

theorem projection_real (z tail : Word) : ∃t≤3*z.length+8,
    let D:=warm projection
    let C:=run D.machine (D.initial (Fields.word (packetWord z tail))) t
    D.stopped C ∧ C.head (port 1)=0 ∧ ∀j b,C.tape (port 1) j b=RawWriter.sourceCell (Fields.word z) j b := by
  obtain ⟨a,path,word⟩:=projected z tail (fun _=>false)
  obtain ⟨t,le,stop,zero,eq⟩:=warmed path
  rw [word] at eq le
  exact ⟨t,by omega,stop,zero,eq⟩

end Paper7.CircuitLanguages.Relativized.Counter.ThinCount
#print axioms Paper7.CircuitLanguages.Relativized.Counter.ThinCount.projection_real
