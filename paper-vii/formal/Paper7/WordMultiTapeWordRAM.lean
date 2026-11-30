import Paper7.WordMultiTapeFlatExecution
import Paper7.WordSimulationMachine

/-! Run the existing dynamic-address word program on the fixed physical
three-tape machine. Program and data reads scan only initialized records
and the preceding writes, with no enumeration of all possible word keys. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter

def cellFields (p : ℕ) : CellPort p ≃ Unit ⊕ (Fin p ⊕ Fin p) where
  toFun | .live=>.inl () | .key i=>.inr (.inl i) | .value i=>.inr (.inr i)
  invFun | .inl _=>.live | .inr (.inl i)=>.key i | .inr (.inr i)=>.value i
  left_inv := by intro x;cases x <;> rfl
  right_inv := by rintro (⟨⟩|(j|j)) <;> rfl

def cellWidth (p : ℕ) := 1+(p+p)
def cellNumber (p : ℕ) : CellPort p ≃ Fin (cellWidth p) :=
  (cellFields p).trans ((finOneEquiv.symm.sumCongr finSumFinEquiv).trans finSumFinEquiv)

def frameWidth (p k c n : ℕ) := k+(c*cellWidth p+(p+(n*cellWidth p+p)))
abbrev Pieces (p k c n : ℕ) := (Fin k) ⊕ ((Fin c × CellPort p) ⊕ (Fin p ⊕ ((Fin n × CellPort p) ⊕ Fin p)))

def frameFields (p k c n : ℕ) : FramePort p k c n ≃ Pieces p k c n where
  toFun
    | .reg j=>.inl j
    | .instruction j f=>.inr (.inl (j,f))
    | .instructionDefault j=>.inr (.inr (.inl j))
    | .memory j f=>.inr (.inr (.inr (.inl (j,f))))
    | .memoryDefault j=>.inr (.inr (.inr (.inr j)))
  invFun
    | .inl j=>.reg j
    | .inr (.inl (j,f))=>.instruction j f
    | .inr (.inr (.inl j))=>.instructionDefault j
    | .inr (.inr (.inr (.inl (j,f))))=>.memory j f
    | .inr (.inr (.inr (.inr j)))=>.memoryDefault j
  left_inv := by intro x;cases x <;> rfl
  right_inv := by rintro (j|(⟨j,f⟩|(j|(⟨j,f⟩|j)))) <;> rfl

def bankNumber (p n : ℕ) : (Fin n × CellPort p) ≃ Fin (n*cellWidth p) :=
  (((Equiv.refl _).prodCongr (cellNumber p)).trans finProdFinEquiv)

def frameNumber (p k c n : ℕ) : FramePort p k c n ≃ Fin (frameWidth p k c n) :=
  let d:=((bankNumber p n).sumCongr (Equiv.refl (Fin p))).trans finSumFinEquiv
  let a:=((Equiv.refl (Fin p)).sumCongr d).trans finSumFinEquiv
  let b:=((bankNumber p c).sumCongr a).trans finSumFinEquiv
  (frameFields p k c n).trans (((Equiv.refl (Fin k)).sumCongr b).trans finSumFinEquiv)

def numberedBlock {I O : Type} {n o : ℕ} (C : Block I O) (i : I≃Fin n) (j : O≃Fin o) :=
  (C.reindex i).project j.symm

def frameProgram (control : Control p k) (c n t : ℕ) :=
  let input:=frameNumber p k c n
  let out:=frameNumber p k c (n+t)
  let B:=numberedBlock (unroll control c n t) input out
  bytecode B (fun z=>⟨z.val,false⟩) (frameWidth p k c n) id

theorem indexed_run (control : Control p k) (c n t : ℕ) (frame : Frame p k c n) :
    let i:=frameNumber p k c n
    let o:=frameNumber p k c (n+t)
    let code:=frameProgram control c n t
    let actual:=run machine (embed (programTape code) (fresh (external (frame ∘ i.symm)))) code.length
    let G:=t*((c+n+t)*(5*p+2)+control.address.gates+control.execute.gates+3*k+1)
    let C:=frameWidth p k c n
    let D:=frameWidth p k c (n+t)
    (∀f,actual.tape 2 (o f).val 0=runSteps control frame t f) ∧
      code.length≤(G+D)*(6*(C+G+D)+3)+D*(2*(C+G+D)+1) := by
  let i:=frameNumber p k c n
  let o:=frameNumber p k c (n+t)
  let B:=numberedBlock (unroll control c n t) i o
  obtain ⟨read,work⟩:=finite_program B (frame ∘ i.symm)
  have restore : (frame ∘ i.symm) ∘ i =frame := by funext z;simp
  refine ⟨fun f=>?_,?_⟩
  · have h:=read (o f)
    simpa only [B,numberedBlock,Block.run_project,Block.run_reindex,restore,Equiv.symm_apply_apply,unroll_correct] using h
  · have g:=unroll_gates control c n t
    have size : B.gates=(unroll control c n t).gates := by simp [B,numberedBlock]
    change _≤_ at work
    rw [size] at work
    exact work.trans (by gcongr)

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.indexed_run
