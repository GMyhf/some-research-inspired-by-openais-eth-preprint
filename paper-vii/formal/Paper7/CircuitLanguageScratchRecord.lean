import Paper7.CircuitLanguageScratchOpen

/-! Run an arbitrary ordinary transducer on one genuine record,
append its actual output and release the entire work bank. The next
record may use an unrelated input, output and running time. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages

def charge (n t h : ℕ) := 7*n+6*t+2*h+14

theorem realized (D : Decider) (out : Fin D.k) (o : Fin D.k→ℤ) (r : Fin D.q→Bool)
    (l x tail text y : Word) (t : ℕ) (pass : let C:=run D.machine (D.initial (Fields.word x)) t
      D.stopped C ∧ C.head out=0 ∧ ∀z b,C.tape out z b=RawWriter.sourceCell (Fields.word y) z b) :
    let q:=l++(record x++tail)
    ∃u≤charge x.length t y.length,∃o' r',travel D out (fresh (files q text l.length) o r)
      (fresh (files q (text++record y) (l++record x).length) o' r') u := by
  let q:=l++(record x++tail)
  let pos:ℤ:=(l++record x).length
  let S:=slide o (D.initial (Fields.word x))
  let E:=seen (input D out) o x.length
  let C:=run D.machine (D.initial (Fields.word x)) t
  let T:=slide o C
  obtain ⟨stop_,head,cells⟩:=pass
  have end_ : run D.machine S t=T := slide_run o D.machine _ t
  have done : D.stopped T := by
    change D.machine.table[code (WordSimulation.MultiTape.read (slide o C))]=none
    rw [slide_read];exact stop_
  obtain ⟨u,lu,active,_,same⟩:=Sequential.earliest D.machine S t (end_ ▸ done)
  obtain ⟨cov,span,opened_⟩:=opened D out o r l x tail text
  obtain ⟨F,valid,range,path⟩:=trace D out (files q text pos) S E o x.length u cov span active
  rw [same,end_] at valid path
  have drop:=deliver D out (files q text pos) T F done
  have outCells (j : ℤ) (b : Fin 2) : (memory T).tape out ((memory T).head out+j) b=RawWriter.sourceCell (Fields.word y) j b := by
    change C.tape out (o out+C.head out+j-o out) b=_
    rw [show C.head out=0 from head,add_zero,add_sub_cancel_left]
    exact cells j b
  obtain ⟨valid',range',printed⟩:=enter_left D out (memory T) F q text y pos T.register valid outCells o (x.length+u) range
  obtain ⟨z,lz,clear⟩:=cleaned D out (files q (text++record y) pos) _ _ T.register o (x.length+u+1) valid' range'
  have finished:=join opened_ (join path (join drop (join printed clear)))
  exact ⟨_,by unfold charge;omega,_,_,finished⟩

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.realized
