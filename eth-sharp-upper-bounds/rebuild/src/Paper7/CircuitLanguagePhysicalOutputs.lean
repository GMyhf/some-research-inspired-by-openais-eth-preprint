import Paper7.CircuitLanguagePhysicalOrigin
import Paper7.CircuitLanguagePhysicalPreimage

/-! Keep every input or result tape outside a callee's placement and
recover each of its actual result tapes. The theorem records arbitrary
cell contents and final head positions from the real joined run. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape Placement Sequential ReductionLanguages

theorem disjoint_right (out j : Fin K) (r : ℕ) (dif : j≠out) : (rightLayout out r).lookup (j.castAdd r)=none := by
  cases eq : (rightLayout out r).lookup (j.castAdd r) with
  | none=>rfl
  | some i=>
    have hit := (rightLayout out r).slot_lookup _ _ eq
    change slot out i=j.castAdd r at hit
    have val := congrArg Fin.val hit
    by_cases zero : i.val=0
    · simp [slot,zero] at val
      exact False.elim (dif (Fin.ext val.symm))
    · simp [slot,zero] at val
      have bound := j.isLt
      omega

theorem postcall (D V : Decider) (out : Fin D.k) (x y : Input) (n u : ℕ)
    (ready : D.stopped (run D.machine (D.initial x) n)) (head : (run D.machine (D.initial x) n).head out=0)
    (cells : ∀z b,(run D.machine (D.initial x) n).tape out z b=RawWriter.sourceCell y z b)
    (finished : V.stopped (run V.machine (V.initial y) u)) :
    ∃t≤n+1+u,let C:=run (call D out V).machine ((call D out V).initial x) t
      let L:=run D.machine (D.initial x) n
      let R:=run V.machine (V.initial y) u
      (call D out V).stopped C ∧ (∀i,C.head (slot out i)=R.head i ∧ C.tape (slot out i)=R.tape i) ∧
      ∀j,j≠out→C.head (j.castAdd V.k)=L.head j ∧ C.tape (j.castAdd V.k)=L.tape j := by
  let E := extended D V.k
  let T := rightLayout out V.k
  let R := Placement.machine T (Layout.refl 2) V.machine
  let C := run E.machine (E.initial x) n
  let S := transfer V.control C
  let Z := run R S u
  have leftView : restrict (leftLayout D.k V.k) (Layout.refl 2) C=run D.machine (D.initial x) n :=
    (Placement.run_exact ..).trans (congrArg (fun s=>run D.machine s n) (extended_start D V.k x))
  have left : E.stopped C := (stopped_exact (leftLayout D.k V.k) _ _ _).mpr (leftView ▸ ready)
  have input : restrict T (Layout.refl 2) S=V.initial y := by
    have H := prepared_input D out V x (Fields.bits y) n head (by simpa only [Fields.word_bits] using cells)
    simpa only [Fields.word_bits] using H
  have rightView : restrict T (Layout.refl 2) Z=run V.machine (V.initial y) u :=
    (Placement.run_exact ..).trans (congrArg (fun s=>run V.machine s u) input)
  have right : R.table[code (read Z)]=none := (stopped_exact T _ _ _).mpr (rightView ▸ finished)
  obtain ⟨t,budget,done,path⟩ := stopped_composition E.machine R V.control (fun _=>false) (E.initial x) n u left right
  refine ⟨t,budget,done,?_,?_⟩
  · intro i
    change (run (Sequential.machine E.machine R V.control) (leftState (fun _=>false) (E.initial x)) t).head _=_ ∧
      (run (Sequential.machine E.machine R V.control) (leftState (fun _=>false) (E.initial x)) t).tape _=_
    rw [path]
    exact ⟨congrArg (fun s : Config V.q V.k 2=>s.head i) rightView,congrArg (fun s : Config V.q V.k 2=>s.tape i) rightView⟩
  · intro j diff
    have saved := blank_preserved T V.machine S u (j.castAdd V.k) (disjoint_right out j V.k diff)
    change (run (Sequential.machine E.machine R V.control) (leftState (fun _=>false) (E.initial x)) t).head _=_ ∧
      (run (Sequential.machine E.machine R V.control) (leftState (fun _=>false) (E.initial x)) t).tape _=_
    rw [path]
    exact ⟨saved.1.trans (congrArg (fun s : Config D.q D.k 2=>s.head j) leftView),
      saved.2.trans (congrArg (fun s : Config D.q D.k 2=>s.tape j) leftView)⟩

theorem compose {D V : Decider} {i : Fin D.k} {j : Fin V.k} {f g : Input→Input} {P Q : ℕ→ℕ}
    (first : PrintsWithin D i f P) (second : PrintsWithin V j g Q) {W : ℕ→ℕ}
    (bound : ∀x,Q (f x).1≤W x.1) :
    PrintsWithin (call D i V) (slot i j) (g ∘ f) (fun n=>P n+1+W n) := by
  intro x
  obtain ⟨s,le,halt,head,cells⟩ := first x
  obtain ⟨u,lu,done,start,word⟩ := second (f x)
  obtain ⟨t,price,stop,target,_⟩ := postcall D V i x (f x) s u halt head cells done
  obtain ⟨atZero,file⟩ := target j
  exact ⟨t,by change t≤P x.1+1+W x.1;have h:=bound x;omega,stop,atZero.trans start,fun z b=>by rw [file];exact word z b⟩

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.postcall
#print axioms Paper7.CircuitLanguages.Preparation.compose
