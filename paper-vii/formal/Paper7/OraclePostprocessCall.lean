import Paper7.OracleFreshTapes
import Paper7.OraclePostprocessRun
import Paper7.OracleOutputHome

/-! An ordinary postprocessor receives a real oracle-produced standard
file at head zero and fresh blank work tapes. The original query port
and all earlier work remain on their own physical tapes. -/
namespace Paper7.CircuitLanguages.Relativized.Postprocess
open WordSimulation WordSimulation.MultiTape Placement Sequential Preparation ReductionLanguages

def call (M : Relativized.Machine q k) (out : Fin k) (D : Decider):=
  machine (Placed.extended M D.k)
    (Placement.machine (rightLayout out D.k) (Layout.refl 2) D.machine) D.control D.accept

theorem prepared (M : Relativized.Machine q k) (out : Fin k) (D : Decider) (A : Word→Bool)
    (x y : Input) (n : ℕ)
    (atStart : (M.execute A 0 (M.initial x) n).head out=0)
    (cells : ∀z b,(M.execute A 0 (M.initial x) n).tape out z b=RawWriter.sourceCell y z b):
    let C:=(Placed.extended M D.k).execute A 0 ((Placed.extended M D.k).initial x) n
    restrict (rightLayout out D.k) (Layout.refl 2) (transfer D.control C)=D.initial y:=by
  let C:=(Placed.extended M D.k).execute A 0 ((Placed.extended M D.k).initial x) n
  have restricted:=Placed.extended_run M D.k x A n
  have head : C.head (out.castAdd D.k)=0:=
    (congrArg (fun s=>s.head out) restricted).trans atStart
  have letters (z : ℤ) (b : Fin 2):C.tape (out.castAdd D.k) z b=RawWriter.sourceCell y z b:=
    (congrArg (fun s=>s.tape out z b) restricted).trans (cells z b)
  apply config_ext
  · rfl
  · funext j
    change C.head (slot out j)=0
    by_cases input : j.val=0
    · simpa [slot,input] using head
    · rw [slot,if_neg input]
      exact (Placed.extra_blank M D.k x A n j).1
  · funext j z b
    rw [source_cells]
    change C.tape (slot out j) z b=_
    by_cases input : j.val=0
    · simpa [slot,input] using letters z b
    · rw [slot,if_neg input,if_neg input]
      exact (Placed.extra_blank M D.k x A n j).2 z b

theorem called (M : Relativized.Machine q k) (out : Fin k) (D : Decider) (A : Word→Bool)
    (x y : Input) (n u : ℕ)
    (ready : M.command (M.execute A 0 (M.initial x) n)=.halt)
    (head : (M.execute A 0 (M.initial x) n).head out=0)
    (cells : ∀z b,(M.execute A 0 (M.initial x) n).tape out z b=RawWriter.sourceCell y z b)
    (finished : D.stopped (MultiTape.run D.machine (D.initial y) u)):
    ∃t≤n+1+u,let S:=(call M out D).execute A 0 ((call M out D).initial x) t
      (call M out D).command S=.halt ∧
      (call M out D).readout S=(MultiTape.run D.machine (D.initial y) u).register D.accept ∧
      ∀i,S.head (slot out i)=(MultiTape.run D.machine (D.initial y) u).head i ∧
        S.tape (slot out i)=(MultiTape.run D.machine (D.initial y) u).tape i:=by
  let E:=Placed.extended M D.k
  let T:=rightLayout out D.k
  let R:=Placement.machine T (Layout.refl 2) D.machine
  let C:=E.execute A 0 (E.initial x) n
  let S:=transfer D.control C
  let Z:=MultiTape.run R S u
  have viewed : restrict (leftLayout k D.k) (Layout.refl 2) C=M.execute A 0 (M.initial x) n:=
    Placed.extended_run M D.k x A n
  have halt : E.command C=.halt:=
    (Placed.stopped (leftLayout k D.k) M _ C).mpr (viewed ▸ ready)
  have input : restrict T (Layout.refl 2) S=D.initial y:=prepared M out D A x y n head cells
  have result : restrict T (Layout.refl 2) Z=MultiTape.run D.machine (D.initial y) u:=
    (Placement.run_exact ..).trans (congrArg (fun s=>MultiTape.run D.machine s u) input)
  have stop : R.table[MultiTape.code (read Z)]=none:=
    (stopped_exact T _ _ _).mpr (result ▸ finished)
  obtain ⟨t,ht,done_,path⟩:=completed E R D.control D.accept A x n u halt stop
  refine ⟨t,ht,done_,?_,?_⟩
  · change (machine E R D.control D.accept).readout
      ((machine E R D.control D.accept).execute A 0 ((machine E R D.control D.accept).initial x) t)=_
    rw [Machine.readout,done_,path]
    change registers true C.register Z.register (rightRef D.accept)=_
    rw [registers_right]
    exact congrArg (fun c : Config D.q D.k 2=>c.register D.accept) result
  · intro i
    constructor
    · change ((machine E R D.control D.accept).execute A 0 ((machine E R D.control D.accept).initial x) t).head _=_
      rw [path]
      exact congrArg (fun c : Config D.q D.k 2=>c.head i) result
    · change ((machine E R D.control D.accept).execute A 0 ((machine E R D.control D.accept).initial x) t).tape _=_
      rw [path]
      exact congrArg (fun c : Config D.q D.k 2=>c.tape i) result

theorem compose {M : Relativized.Machine q k} {out : Fin k} {D : Decider} {j : Fin D.k}
    {A : Word→Bool} {f g : Input→Input} {P Q W : ℕ→ℕ}
    (first : OutputHome.PrintsWithin M out A f P) (second : Preparation.PrintsWithin D j g Q)
    (bound : ∀x,Q (f x).1≤W x.1):
    OutputHome.PrintsWithin (call M out D) (slot out j) A (g ∘ f) (fun n=>P n+1+W n):=by
  intro x
  obtain ⟨n,hn,halt,head,cells⟩:=first x
  obtain ⟨u,hu,stop,zero,bytes⟩:=second (f x)
  obtain ⟨t,ht,done_,_,view⟩:=called M out D A x (f x) n u halt head cells stop
  have cost:=bound x
  refine ⟨t,by change t≤P x.1+1+W x.1;omega,done_,(view j).1.trans zero,?_⟩
  intro z b;rw [(view j).2];exact bytes z b

#print axioms called
#print axioms compose
end Paper7.CircuitLanguages.Relativized.Postprocess
