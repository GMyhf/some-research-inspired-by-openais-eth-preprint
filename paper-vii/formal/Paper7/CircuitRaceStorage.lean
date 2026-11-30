import Paper7.CircuitRaceInitial

/-! The zipper never stores elapsed time. Its endpoints remain in the
ordinary machine's actual visited head window together with its source
file. Thus a polynomial-space candidate has polynomial-size snapshots, even after an exponential number of rounds. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Tape.Window (z:Tape) (h lo hi:ℤ):Prop :=
  lo≤h-(z.left.length:ℤ) ∧ h+z.right.length+1≤hi

theorem Tape.window_update (z:Tape) (a:Cell) (d:Fin 3) (h lo hi:ℤ)
    (old:z.Window h lo hi) (near:lo≤h+displacement d ∧ h+displacement d+1≤hi):
    (z.update a d).Window (h+displacement d) lo hi:=by
  obtain ⟨l,c,r⟩:=z
  fin_cases d
  · cases l with
    | nil=>
      norm_num [Tape.Window,Tape.update,Tape.move,Tape.put,Tape.leftward,displacement] at *
      omega
    | cons b ls=>
      simp only [Tape.Window,Tape.update,Tape.move,Tape.put,Tape.leftward,List.tail_cons,List.length_cons] at *
      norm_num [displacement] at *
      omega
  · simpa [Tape.Window,Tape.update,Tape.move,Tape.put,displacement] using old
  · cases r with
    | nil=>
      simp only [Tape.Window,Tape.update,Tape.move,Tape.put,Tape.rightward,List.tail_nil,List.length_nil] at *
      norm_num [displacement] at *
      omega
    | cons b rs=>
      simp only [Tape.Window,Tape.update,Tape.move,Tape.put,Tape.rightward,List.tail_cons,List.length_cons] at *
      norm_num [displacement] at *
      omega

theorem Tape.window_size (z:Tape) (h:ℤ) (N W:ℕ)
    (ok:z.Window h (-(W:ℤ)) (N+W+1)):
    z.left.length+z.right.length+1≤N+2*W+1:=by
  obtain ⟨left,right⟩:=ok
  omega

theorem Tape.file_size (z:Tape):z.file.length≤4*(z.left.length+z.right.length+1)+1:=by
  rw [Tape.file,NativeDfsLeaf.Product.pair_size,List.length_append,cells_length,cells_length]
  simp only [cell,List.length_cons,List.length_nil]
  omega

theorem words_size (f:Fin k→Word) (B:ℕ) (h:∀i,(f i).length≤B):
    (words f).length≤k*(2*B+1):=by
  induction k with
  | zero=>simp [words]
  | succ k ih=>
    change (pair (f 0) (words (fun j=>f j.succ))).length≤_
    rw [NativeDfsLeaf.Product.pair_size,show (k+1)*(2*B+1)=k*(2*B+1)+(2*B+1) by ring]
    have tail:=ih (fun j=>f j.succ) (fun j=>h j.succ)
    have head:=h 0
    omega

theorem Configuration.file_size (s:Configuration q k) (B:ℕ)
    (h:∀i,(s.tapes i).left.length+(s.tapes i).right.length+1≤B):
    s.file.length≤2*q+1+k*(8*B+3):=by
  rw [Configuration.file,NativeDfsLeaf.Product.pair_size,List.length_ofFn]
  have size:∀i,((s.tapes i).file).length≤4*B+1:=fun i=>
    (Tape.file_size _).trans (by have:=h i;omega)
  have cap:=words_size (fun i=>(s.tapes i).file) (4*B+1) size
  have ar:2*(4*B+1)+1=8*B+3:=by omega
  rw [ar] at cap;omega

theorem Configuration.initial_window (D:Decider) (x:Word) (W:ℕ) (i:Fin D.k):
    ((Configuration.initial D x).tapes i).Window 0 (-(W:ℤ)) (x.length+W+1):=by
  by_cases h:i.val=0
  · simp only [Configuration.initial,if_pos h,Tape.load,Tape.fromList,Tape.Window,List.length_nil,
      zero_add,List.length_tail,marked,List.length_append,List.length_map,List.length_cons]
    omega
  · simp only [Configuration.initial,if_neg h,Tape.empty,Tape.Window,List.length_nil,zero_add]
    omega

theorem Configuration.run_window (D:Decider) (x:Word) (W t:ℕ)
    (bounded:∀j≤t,∀i:Fin D.k,-(W:ℤ)≤(WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) j).head i ∧
      (WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) j).head i≤W):
    ∀i,((Configuration.run D x t).tapes i).Window
      ((WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) t).head i) (-(W:ℤ)) (x.length+W+1):=by
  induction t with
  | zero=>exact Configuration.initial_window D x W
  | succ t ih=>
    have old:=ih (fun j hj=>bounded j (by omega))
    let C:=WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) t
    let s:=Configuration.run D x t
    have rep:Represents C s:=Configuration.run_represents D x t
    have eq:D.machine.table[code (WordSimulation.MultiTape.read C)]=s.choice D:=
      congrArg (fun v:Query D.q D.k 2→Bool=>D.machine.table.get (code v)) rep.read
    intro i
    change ((s.next D).tapes i).Window ((step D.machine C).head i) _ _
    cases choice:s.choice D with
    | none=>
      rw [halted _ _ (eq.trans choice),Configuration.next,choice,Option.elim_none]
      exact old i
    | some a=>
      have head:(WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) (t+1)).head i=
          C.head i+displacement (a.move i):=by
        change (step D.machine C).head i=_
        rw [step,result,eq,choice,Option.getD_some];rfl
      have near:=bounded (t+1) le_rfl i
      rw [head] at near
      rw [step,result,eq,choice,Option.getD_some,Configuration.next,choice,Option.elim_some]
      exact Tape.window_update (s.tapes i) (ofGlyph (a.write i)) (a.move i) (C.head i) _ _ (old i)
        ⟨near.1,by omega⟩

theorem Configuration.run_size (D:Decider) (x:Word) (W t:ℕ)
    (bounded:∀j≤t,∀i:Fin D.k,-(W:ℤ)≤(WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) j).head i ∧
      (WordSimulation.MultiTape.run D.machine (D.initial (Fields.word x)) j).head i≤W):
    (Configuration.run D x t).file.length≤2*D.q+1+D.k*(8*(x.length+2*W+1)+3):=by
  exact Configuration.file_size _ _ (fun i=>Tape.window_size _ _ _ _ (Configuration.run_window D x W t bounded i))

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.Configuration.run_size
