import Paper7.CircuitOracleThinCountSubmit

/-! Submit an entire run-time address list on the same oracle. The
finite transition table takes exactly three times the sum of address
lengths plus three transitions per record and one initial transition. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.QueryList
open Preparation Preparation.Scratch.Map Streams WordSimulation.MultiTape

theorem payload (l u w tail out : Word) (A : Word→Bool) (e : ℕ) :
    let q:=Fields.word (l++(pairs w++tail))
    device.execute A e (active q (state 0 l.length u) out) (2*w.length)=
      active q (state 0 (l.length+2*w.length) (u++w)) out := by
  induction w generalizing l u e with
  | nil=>simp [pairs,Machine.execute]
  | cons b bs ih=>
    let q:=Fields.word (l++true::b::(pairs bs++tail))
    have step:=digit l u (pairs bs++tail) out b A e
    have rest:=ih (l++[true,b]) (u++[b]) (e+2)
    have pos : l.length+2+2*bs.length=l.length+2*(bs.length+1) := by omega
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append,pos] at rest
    change device.execute A e (active q (state 0 l.length u) out) (2*(bs.length+1))=active q _ out
    rw [show 2*(bs.length+1)=2+2*bs.length by omega,Machine.execute_add,
      show device.execute A e (active q (state 0 l.length u) out) 2=_ from step]
    exact rest

theorem requested (l w tail out : Word) (A : Word→Bool) (e : ℕ) :
    let q:=Fields.word (l++(record w++tail))
    device.execute A e (active q (state 0 l.length []) out) (visitFee w)=
      active q (state 0 (l++record w).length []) (A w::out) := by
  let q:=Fields.word (l++(record w++tail))
  have ran:=payload l [] w (false::tail) out A e
  have ask:=delimiter (l++pairs w) w tail out A (e+2*w.length) (by omega)
  have pos : (l++pairs w).length=l.length+2*w.length := by simp [pairs_size]
  have size : (l++record w).length=l.length+2*w.length+1 := by simp [record,pairs_size];omega
  simp only [List.append_assoc,pos] at ask
  change device.execute A e (active q (state 0 l.length []) out) (visitFee w)=_
  rw [show visitFee w=2*w.length+(1+(w.length+2)) by unfold visitFee;omega,Machine.execute_add,size]
  have eq : q=Fields.word (l++(pairs w++false::tail)) := by simp [q,record]
  rw [eq]
  dsimp only at ran
  rw [List.nil_append] at ran
  rw [ran]
  simpa only [record,List.append_assoc,List.singleton_append] using ask

def time (xs : List Word) := (xs.map visitFee).sum
theorem records_run (l : Word) (xs : List Word) (A : Word→Bool) (e : ℕ) (out : Word) :
    let q:=Fields.word (l++records xs)
    device.execute A e (active q (state 0 l.length []) out) (time xs)=
      active q (state 0 (l++records xs).length []) ((xs.map A).reverse++out) := by
  induction xs generalizing l e out with
  | nil=>simp [records,time,Machine.execute]
  | cons w ws ih=>
    have one:=requested l w (records ws) out A e
    have rest:=ih (l++record w) (e+visitFee w) (A w::out)
    simp only [List.append_assoc] at rest
    change device.execute A e (active _ (state 0 l.length []) out) (visitFee w+time ws)=_
    rw [Machine.execute_add]
    dsimp only at one
    rw [show records (w::ws)=record w++records ws from rfl,one]
    simpa only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using rest

theorem complete (xs : List Word) (A : Word→Bool) :
    let x:=Fields.word (records xs)
    let C:=device.execute A 0 (device.initial x) (1+time xs)
    device.command C=.halt ∧ C.head (Fin.last _)=xs.length ∧
      ∀z b,C.tape (Fin.last _) z b=RawWriter.sourceCell (Fields.word (xs.map A)) z b := by
  let x:=Fields.word (records xs)
  have boot : device.execute A 0 (device.initial x) 1=active x (state 0 0 []) [] := Streams.initialized program x A
  have all:=records_run [] xs A 1 []
  simp only [List.nil_append,List.length_nil,List.append_nil] at all
  have end_ : device.execute A 0 (device.initial x) (1+time xs)=
      active x (state 0 (records xs).length []) (xs.map A).reverse := by rw [Machine.execute_add,boot,Nat.zero_add];exact all
  dsimp only
  rw [show Fields.word (records xs)=x from rfl,end_]
  have op : program.fetch 0 (snapshot x (state 0 (records xs).length []))=.stop := by
    change (if RawWriter.sourceCell x (records xs).length 1 then _ else _)=_
    rw [show RawWriter.sourceCell x (records xs).length 1=false from raw_blank _];rfl
  refine ⟨?_,?_,?_⟩
  · change program.fetch (state 0 (records xs).length []).pc _=.stop at op
    rw [show device.command _=_ from commands program x (state 0 (records xs).length []) (xs.map A).reverse,op]
  · change extend _ ((xs.map A).reverse.length:ℤ) (Fin.last _)=_
    simp
  · intro z b
    change extend _ (outTape (xs.map A).reverse) (Fin.last _) z b=_
    rw [outside];exact output_cells _ _ _

end Paper7.CircuitLanguages.Relativized.Counter.QueryList
#print axioms Paper7.CircuitLanguages.Relativized.Counter.QueryList.complete
