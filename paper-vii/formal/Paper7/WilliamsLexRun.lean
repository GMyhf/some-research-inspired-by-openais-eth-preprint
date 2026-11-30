import Paper7.WilliamsLexTransitions

namespace Paper7.WilliamsLex
open WordSimulation.MultiTape CircuitLanguages.Relativized
open CircuitLanguages.Preparation.CountCompiler.Sharp
def encode (w:Word):Word:=w.flatMap (fun b=>[true,b])
theorem encode_size (w:Word):(encode w).length=2*w.length:=by
  induction w with | nil=>rfl | cons v w ih=>simp [encode,List.flatMap_cons] at ih ⊢;omega
def prepared (header:Word) (i:ℕ):Word:=encode header++false::List.replicate i true
def digit (A:Word→Bool) (Y:Word):Bool:=!(A (Y++[false]))
def choice (A:Word→Bool):(i:ℕ)→Word→Bool
  | 0,Y=>digit A Y
  | i+1,Y=>choice A i (Y++[digit A Y])
theorem header_loop (A:Word→Bool) (r l Y tail:Word) (e:ℕ):
    let X:=l++(encode r++tail)
    machine.execute A e (view (control 0) (l.length:ℤ) (Y.length:ℤ) X Y) (2*r.length)=
      view (control 0) ((l++encode r).length:ℤ) ((Y++r).length:ℤ) X (Y++r):=by
  induction r generalizing l Y e with
  | nil=>simp [encode,Machine.execute]
  | cons b r ih=>
    let X:=l++true::b::(encode r++tail)
    have ht:wordCell X (l.length:ℤ) 0=true:=by rw [show X=l++true::(b::(encode r++tail)) from rfl,cell_here];rfl
    have hc:wordCell X ((l.length:ℤ)+1) 0=b:=by
      rw [show X=(l++[true])++b::(encode r++tail) by simp [X],show (l.length:ℤ)+1=((l++[true]).length:ℤ) by simp,cell_here];rfl
    have len:2*(b::r).length=(2*r.length+1)+1:=by simp;omega
    dsimp only;rw [len,Machine.execute,Machine.execute]
    change machine.execute A ((e+1)+1) (machine.tick A (e+1) (machine.tick A e (view (control 0) _ _ X Y))) _=_
    rw [tag_step A e X Y _ _ true ht,if_pos rfl,copy_step A (e+1) X Y _ b hc]
    have result:=ih (l++[true,b]) (Y++[b]) (e+1+1)
    simpa only [X,encode,List.flatMap_cons,List.cons_append,List.nil_append,List.length_append,
      List.length_cons,List.length_nil,List.append_assoc,List.singleton_append,Nat.cast_add,Nat.cast_ofNat,
      Nat.zero_add,Nat.cast_one,Int.add_assoc] using result
theorem prefix_loop (A:Word→Bool) (n:ℕ) (l Y:Word) (e:ℕ) (ready:Y.length≤e):
    let X:=l++List.replicate n true
    let C:=machine.execute A e (view (control 2) (l.length:ℤ) (Y.length:ℤ) X Y) (2*(n+1))
    machine.command C=.halt ∧ machine.readout C=choice A n Y:=by
  induction n generalizing l Y e with
  | zero=>
    let X:=l++List.replicate 0 true
    have end_:wordCell X (l.length:ℤ) 0=false:=by simp only [X,List.replicate_zero,List.append_nil,cell_end];rfl
    have path:machine.execute A e (view (control 2) (l.length:ℤ) (Y.length:ℤ) X Y) (2*(0+1))=
        view (control 4 (digit A Y)) (l.length:ℤ) (Y.length:ℤ) X (Y++[digit A Y]):=by
      simp only [Machine.execute]
      rw [write_step,ask_step A (e+1) X Y _ false end_ (by omega)];rfl
    dsimp only
    change machine.command (machine.execute A e (view (control 2) (l.length:ℤ) (Y.length:ℤ) X Y) (2*(0+1)))=.halt ∧ _
    rw [path];exact stopped ..
  | succ n ih=>
    let X:=l++List.replicate (n+1) true
    have bit:wordCell X (l.length:ℤ) 0=true:=by rw [show X=l++true::List.replicate n true by simp [X,List.replicate_succ],cell_here];rfl
    have path:machine.execute A e (view (control 2) (l.length:ℤ) (Y.length:ℤ) X Y) 2=
        view (control 2) ((l.length:ℤ)+1) ((Y.length:ℤ)+1) X (Y++[digit A Y]):=by
      simp only [Machine.execute]
      rw [write_step,ask_step A (e+1) X Y _ true bit (by omega)];rfl
    have len:2*(n+1+1)=2+2*(n+1):=by omega
    dsimp only
    change machine.command (machine.execute A e (view (control 2) (l.length:ℤ) (Y.length:ℤ) X Y) (2*(n+1+1)))=.halt ∧
      machine.readout (machine.execute A e (view (control 2) (l.length:ℤ) (Y.length:ℤ) X Y) (2*(n+1+1)))=_
    rw [len,Machine.execute_add,path]
    have run_:=ih (l++[true]) (Y++[digit A Y]) (e+2) (by simp;omega)
    simpa only [X,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,List.append_assoc,
        List.singleton_append,List.replicate_succ,choice] using run_
theorem original (A:Word→Bool) (header:Word) (i:ℕ):
    let x:=CircuitLanguages.Fields.word (prepared header i)
    let C:=machine.execute A 0 (machine.initial x) (2*header.length+1+2*(i+1))
    machine.command C=.halt ∧ machine.readout C=choice A i header:=by
  let tail:=List.replicate i true;let X:=prepared header i
  have hd:=header_loop A header [] [] (false::tail) 0
  simp only [List.nil_append,List.length_nil,Nat.cast_zero] at hd
  have tag:wordCell X ((encode header).length:ℤ) 0=false:=by rw [show X=encode header++false::tail from rfl,cell_here];rfl
  have ready:header.length≤(0+2*header.length)+1:=by omega
  have run_:=prefix_loop A i (encode header++[false]) header _ ready
  change machine.execute A 0 (view (control 0) 0 0 X []) _=view (control 0) _ _ X header at hd
  have take_:machine.execute A (0+2*header.length) (view (control 0) ((encode header).length:ℤ) (header.length:ℤ) X header) 1=
      view (control 2) (((encode header).length:ℤ)+1) (header.length:ℤ) X header:=by
    simp only [Machine.execute];exact tag_step A _ X header _ _ false tag
  dsimp only
  change machine.command (machine.execute A 0 (machine.initial (CircuitLanguages.Fields.word X)) _) = .halt ∧
      machine.readout (machine.execute A 0 (machine.initial (CircuitLanguages.Fields.word X)) _) = _
  rw [start,Machine.execute_add,Machine.execute_add,hd,take_]
  -- finished header and its delimiter
  simpa only [X,prepared,tail,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,
    List.append_assoc,List.singleton_append,Nat.zero_add,Nat.add_assoc] using run_
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.original
