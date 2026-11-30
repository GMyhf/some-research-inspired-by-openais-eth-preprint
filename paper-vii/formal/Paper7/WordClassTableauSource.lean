import Paper7.WordClassTableauLanes
import Paper7.WordClassTemplatePrinter

noncomputable section
namespace Paper7.WordClass.Physical.Tableau
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation WordSimulation.MultiTape Interpreter BooleanTree UniformTableau
open CounterCode.Stmt.Emitter
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def ports (D:Decider) (slot:Fin D.k) (n t q:ℕ):=List.ofFn (fun j:Fin q=>position_ D slot n t j.val)

def source (D:Decider) (slot:Fin D.k) (n t q:ℕ) (fit:q≤n+t+1):Mutable.Assembly where
  n:=n
  arena:=arena D n t
  body:=raw D n t
  ports:=ports D slot n t q
  allocated:=allocated D n t
  legal:=inside D n t
  named:=by
    intro j h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    exact legal_position D slot n t _ (i.isLt.trans_le fit)

theorem return_eq (D:Decider) (slot:Fin D.k) (x:Fin n→Bool) (t q:ℕ) (fit:q≤n+t+1):
    Mutable.return_ (source D slot n t q fit) x=
      List.ofFn (fun j:Fin q=>(MultiTape.run D.machine (D.initial ⟨n,x⟩) t).tape slot j.val 0) := by
  change (ports D slot n t q).map (fun i:ℕ=>rows 0 (Flat.external x) (raw D n t) i)=_
  rw [ports,mapOfFn]
  apply congrArg List.ofFn;funext j
  exact output_bit D slot x t j.val (j.isLt.trans_le fit)

theorem frame_entries (xs:List I) (f:I→Physical.W):
    FoldFiles.frames (xs.map f)=xs.flatMap (fun i=>Files.pair (f i) []) := by
  induction xs with
  | nil=>rfl
  | cons x xs h=>
    simp only [List.map_cons,FoldFiles.frames,List.flatMap_cons,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_nil,List.append_assoc] at *
    rw [h]

theorem index_names {α:Type} {s:α→Physical.W} {n:α→ℕ} (f:(a:α)→Fin (n a)→ℕ)
    (size:Num s n) (one:Num (indexed s n) (fun a=>f a.1 a.2)) : Prints s (fun a=>names (List.ofFn (f a))) := by
  have each:=one.both (constant (indexed s n) [])
  apply (ChoiceGrid.collect s n (fun a i=>Files.pair (tally (f a i)) []) size each).congr
  intro a
  unfold names
  rw [frame_entries,List.ofFn_eq_map,List.flatMap_map]

def outputTerm (D:Decider) (o:Fin D.k):Term 3:=
  let n:Term 3:=.var 0
  let t:Term 3:=.var 1
  let j:Term 3:=.var 2
  let span:=window n t
  laneTerm D.q (baseTerm D.q D.k 2 n t span) span (.inr (o,(0:Fin 2))) (t.plus j)

theorem evaluated_position (D:Decider) (o:Fin D.k) (n t j:ℕ):
    (outputTerm D o).eval (![n,t,j])=position_ D o n t j := by
  simp only [outputTerm,lane_value,base_value,window_value,Term.plus,Term.eval,Bin.eval]
  rfl

theorem generated {α:Type} {s:α→Physical.W} (D:Decider) (slot:Fin D.k) (n t q:α→ℕ)
    (size:Num s n) (clock:Num s t) (length_:Num s q) (fit:∀a,q a≤n a+t a+1) :
    Prints s (fun a=>Mutable.file (source D slot (n a) (t a) (q a) (fit a))) := by
  let v:=fun a=>env (n a) (t a)
  have params (i:Fin 2):Num s (fun a=>v a i):=by fin_cases i <;> first |exact size|exact clock
  have body:=Templates.emitted (schema D) params
  have room:=Templates.number (storage D) params
  let S:=indexed s q
  have pre:Prints S (s∘Sigma.fst):=(copy S).first
  have all_ (i:Fin 3):Num S (fun p=>(![n p.1,t p.1,p.2.val]:Fin 3→ℕ) i):=by
    fin_cases i <;> first |exact pre.then_ (size.reindex Sigma.fst)|exact pre.then_ (clock.reindex Sigma.fst)|exact (copy S).second
  have loc:Num S (fun p=>position_ D slot (n p.1) (t p.1) p.2.val):=
    (Templates.number (outputTerm D slot) all_).congr (fun p=>congrArg tally (evaluated_position ..))
  exact room.both (body.both (index_names _ length_ loc))

end Paper7.WordClass.Physical.Tableau
#print axioms Paper7.WordClass.Physical.Tableau.generated
