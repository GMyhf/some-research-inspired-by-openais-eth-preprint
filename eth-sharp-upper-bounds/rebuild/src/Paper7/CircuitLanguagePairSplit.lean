import Paper7.CircuitOracleTaggedVerifier
import Paper7.CircuitLanguageOrdinaryPrinter

/-! Split the actual self-delimiting pair on the original source tape.
The first word is copied to the physical output; the source head ends
on the first candidate-witness cell and the source tape is unchanged. -/
namespace Paper7.CircuitLanguages.Preparation.PairSplit
open Relativized Counter WordSimulation.MultiTape

def code : Code 1 4 := ⟨0,2,fun pc sn =>
  if pc=0 then
    if sn.present then if sn.value then .move ⟨0,.right,fun _ => .right,none⟩
      else .move ⟨1,.right,fun _ => .stay,none⟩ else .move (idle 3)
  else if pc=1 then
    if sn.zero 0 then .move (idle 2) else if sn.present then
      .move ⟨1,.right,fun _ => .left,some sn.value⟩ else .move (idle 3)
  else .stop⟩

def config (q : Fin 4) (pos count : ℕ) (w : Word) : State 1 4 := ⟨q,pos,fun _ => count,w.reverse⟩

theorem head_yes (l tail : Word) (A : Word→Bool) (n : ℕ) :
    tick code (Fields.word (l++true::tail)) A (config 0 l.length n [])=config 0 (l.length+1) (n+1) [] := by
  simp [tick,code,config,snapshot,Tagged.at_first,edit,Move.int,Move.code,Move.nat,displacement,emit]

theorem head_sep (l tail : Word) (A : Word→Bool) (n : ℕ) :
    tick code (Fields.word (l++false::tail)) A (config 0 l.length n [])=config 1 (l.length+1) n [] := by
  simp [tick,code,config,snapshot,Tagged.at_first,edit,Move.int,Move.code,Move.nat,displacement,emit]

theorem header (l t : Word) (A : Word→Bool) (n h : ℕ) :
    steps code (Fields.word (l++(List.replicate n true++(false::t)))) A (config 0 l.length h []) (n+1)=
      config 1 (l.length+n+1) (h+n) [] := by
  induction n generalizing l h with
  | zero => simpa [steps] using head_sep l t A h
  | succ n ih =>
    let tail := List.replicate n true++(false::t)
    change steps code (Fields.word (l++true::tail)) A (config 0 l.length h []) (n+1+1)=_
    rw [show n+1+1=1+(n+1) by omega,add_steps]
    simp only [steps,head_yes]
    have again := ih (l++[true]) (h+1)
    simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,tail,
      Nat.add_assoc,Nat.add_comm 1 n] using again

theorem copy_digit (l t w : Word) (A : Word→Bool) (b : Bool) (n : ℕ) :
    tick code (Fields.word (l++b::t)) A (config 1 l.length (n+1) w)=config 1 (l.length+1) n (w++[b]) := by
  simp [tick,code,config,snapshot,Tagged.at_first,edit,Move.int,Move.code,Move.nat,displacement,emit]

theorem copy_word (l w tail out : Word) (A : Word→Bool) :
    steps code (Fields.word (l++(w++tail))) A (config 1 l.length w.length out) w.length=
      config 1 (l.length+w.length) 0 (out++w) := by
  induction w generalizing l out with
  | nil => simp [steps]
  | cons b w ih =>
    rw [List.length_cons,Nat.add_comm w.length 1,add_steps]
    simp only [steps,List.cons_append]
    rw [show 1+w.length=w.length+1 by omega,copy_digit]
    have again := ih (l++[b]) (out++[b])
    simpa only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,Nat.add_assoc,
      Nat.add_comm 1 w.length] using again

theorem good (x : ReductionLanguages.Input) (A : Word→Bool) (out : Word) (n : ℕ) :
    tick code x A (config 1 n 0 out)=config 2 n 0 out := by
  simp [tick,code,config,snapshot,idle,edit,Move.int,Move.code,Move.nat,displacement,emit]

theorem pair_run (x y : Word) (A : Word→Bool) :
    let z := Fields.word (Tagged.pairWord x y)
    steps code z A (zeroState code) (2*x.length+2)=config 2 (2*x.length+1) 0 x := by
  let ones := List.replicate x.length true
  let seen := ones++[false]
  let z := Fields.word (Tagged.pairWord x y)
  have pre : steps code z A (zeroState code) (x.length+1)=config 1 seen.length x.length [] := by
    simpa [z,Tagged.pairWord,Fields.unary,seen,ones,List.append_assoc,zeroState,code,config] using header [] (x++y) A x.length 0
  have written : steps code z A (config 1 seen.length x.length []) x.length=config 1 (seen.length+x.length) 0 x := by
    simpa [z,Tagged.pairWord,Fields.unary,seen,ones,List.append_assoc] using copy_word seen x y [] A
  change steps code z A _ _=_
  rw [show 2*x.length+2=(x.length+1+x.length)+1 by omega,add_steps,add_steps,pre,written]
  simpa [steps,seen,ones,show 2*x.length+1=x.length+1+x.length by omega] using good z A x (seen.length+x.length)

end Paper7.CircuitLanguages.Preparation.PairSplit
#print axioms Paper7.CircuitLanguages.Preparation.PairSplit.pair_run
