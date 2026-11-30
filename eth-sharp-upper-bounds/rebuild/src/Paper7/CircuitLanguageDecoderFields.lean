import Paper7.CircuitLanguageDecoderTape

/-! Read one arbitrary self-delimiting word inside a nested pair.
The emitting pass retains the exact binary digits, the unary delimiter
and the payload length. The silent pass advances over the other
descriptor with the decoded length and the output tape preserved. -/
namespace Paper7.CircuitLanguages.Preparation.Decoder.FieldsPass
open Relativized Counter WordSimulation.MultiTape

def copied (keep : Bool) (w : Word) := if keep then w else []
def plus (keep : Bool) (k : ℕ) := if keep then k else 0
def bit (keep b : Bool) := if keep then some b else none
def code (keep : Bool) : Code 10 3 := ⟨0,2,fun p s=>if p=0 then
    if s.value then .move ⟨0,.right,fun i=>if i=1 ∨ keep=true ∧ i=5 then .right else .stay,bit keep true⟩
    else .move ⟨1,.right,fun _=>.stay,bit keep false⟩
  else if p=1 then if s.zero 1 then .move (idle 2)
    else .move ⟨1,.right,fun i=>if i=1 then .left else .stay,bit keep s.value⟩
  else .stop⟩
def stage (p : Fin 3) (k h v : ℕ) (out : Word) :=
  ((⟨k,(WitnessLength.clean 0 0 0 v h out).reg,out⟩:Data 10).atPC p)

theorem yes (keep : Bool) (l tail out : Word) (h v : ℕ) (A : Word→Bool) :
    tick (code keep) (Fields.word (l++true::tail)) A (stage 0 l.length h v out)=
      stage 0 (l.length+1) (h+1) (v+plus keep 1) (out++copied keep [true]) := by
  cases keep <;> simp +decide [code,tick,stage,Data.atPC,bit,copied,plus,snapshot,Tagged.at_first,edit,Move.int,
    displacement,emit,WitnessLength.clean]
  all_goals funext i;fin_cases i <;> simp +decide [Move.nat]

theorem delim (keep : Bool) (l tail out : Word) (h v : ℕ) (A : Word→Bool) :
    tick (code keep) (Fields.word (l++false::tail)) A (stage 0 l.length h v out)=
      stage 1 (l.length+1) h v (out++copied keep [false]) := by
  cases keep <;> simp +decide [code,tick,stage,Data.atPC,bit,copied,snapshot,Tagged.at_first,edit,Move.int,
    displacement,emit,WitnessLength.clean,Move.nat]

theorem digit (keep : Bool) (l tail out : Word) (h v : ℕ) (b : Bool) (A : Word→Bool) :
    tick (code keep) (Fields.word (l++b::tail)) A (stage 1 l.length (h+1) v out)=
      stage 1 (l.length+1) h v (out++copied keep [b]) := by
  cases keep <;> simp +decide [code,tick,stage,Data.atPC,bit,copied,snapshot,Tagged.at_first,edit,Move.int,Move.code,
    displacement,emit,WitnessLength.clean]
  all_goals funext i;fin_cases i <;> simp +decide [Move.nat]

theorem last (keep : Bool) (x : ReductionLanguages.Input) (k v : ℕ) (out : Word) (A : Word→Bool) :
    tick (code keep) x A (stage 1 k 0 v out)=stage 2 k 0 v out := by
  cases keep <;> simp +decide [code,tick,stage,Data.atPC,snapshot,idle,edit,Move.int,Move.nat,displacement,emit,WitnessLength.clean]

theorem heading (keep : Bool) (l tail out : Word) (n h v : ℕ) (A : Word→Bool) :
    steps (code keep) (Fields.word (l++(Fields.unary n++tail))) A (stage 0 l.length h v out) (n+1)=
      stage 1 (l.length+n+1) (h+n) (v+plus keep n) (out++copied keep (Fields.unary n)) := by
  induction n generalizing l h v out with
  | zero=>simpa [Fields.unary,plus] using delim keep l tail out h v A
  | succ n ih=>
    let z:=Fields.unary n++tail
    have first:=yes keep l z out h v A
    have rest:=ih (l++[true]) (out++copied keep [true]) (h+1) (v+plus keep 1)
    rw [show n+1+1=1+(n+1) by omega,add_steps]
    rw [show l++(Fields.unary (n+1)++tail)=l++true::z from rfl]
    apply (congrArg (fun state=>steps (code keep) (Fields.word (l++true::z)) A state (n+1)) first).trans
    cases keep <;> simpa only [z,Fields.unary,List.replicate_succ,List.cons_append,copied,plus,Bool.false_eq_true,if_false,if_true,
      Nat.add_zero,List.append_nil,List.reverse_reverse,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,
      Nat.add_assoc,Nat.add_comm 1 n] using rest

theorem payload (keep : Bool) (l w tail out : Word) (v : ℕ) (A : Word→Bool) :
    steps (code keep) (Fields.word (l++(w++tail))) A (stage 1 l.length w.length v out) w.length=
      stage 1 (l.length+w.length) 0 v (out++copied keep w) := by
  induction w generalizing l out with
  | nil=>cases keep <;>simp [steps,copied]
  | cons b w ih=>
    have first:=digit keep l (w++tail) out w.length v b A
    rw [List.length_cons,show w.length+1=1+w.length by omega,add_steps]
    rw [List.cons_append,show 1+w.length=w.length+1 by omega]
    apply (congrArg (fun state=>steps (code keep) (Fields.word (l++b::(w++tail))) A state w.length) first).trans
    have rest:=ih (l++[b]) (out++copied keep [b])
    cases keep <;> simpa only [copied,Bool.false_eq_true,if_false,if_true,List.append_nil,List.length_append,List.length_singleton,
      List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_comm 1 w.length] using rest

theorem passed (keep : Bool) (l w tail out : Word) (v : ℕ) (A : Word→Bool) :
    let pre:=Fields.unary w.length++w
    let x:=Fields.word (l++(pre++tail))
    let end_:=l++pre
    Runs (.ofCode (code keep)) x A ⟨l.length,(WitnessLength.clean 0 0 0 v 0 out).reg,out⟩
      ⟨end_.length,(WitnessLength.clean 0 0 0 (v+plus keep w.length) 0 []).reg,out++copied keep pre⟩ (2*w.length+2) := by
  let pre:=Fields.unary w.length++w
  let x:=Fields.word (l++(pre++tail))
  let mid:=l++Fields.unary w.length
  let o:=out++copied keep (Fields.unary w.length)
  have a:=heading keep l (w++tail) out w.length 0 v A
  have b:=payload keep mid w tail o (v+plus keep w.length) A
  have c:=last keep x (mid.length+w.length) (v+plus keep w.length) (o++copied keep w) A
  have left : mid.length=l.length+w.length+1:=by simp [mid,Fields.unary];omega
  have right : (l++pre).length=mid.length+w.length:=by simp [mid,pre,Nat.add_assoc]
  have bytes : o++copied keep w=out++copied keep pre:=by cases keep <;> simp [o,copied,pre,List.append_assoc]
  rw [show l++(Fields.unary w.length++(w++tail))=l++(pre++tail) by simp [pre,List.append_assoc]] at a
  rw [←left,Nat.zero_add] at a
  change steps (code keep) (Fields.word (mid++(w++tail))) A _ _=_ at b
  rw [show mid++(w++tail)=l++(pre++tail) by simp only [mid,pre,List.append_assoc]] at b
  refine ⟨(2:Fin 3),2*w.length+2,le_rfl,?_,rfl⟩
  change steps (code keep) x A (stage 0 l.length 0 v out) (2*w.length+2)=stage 2 (l++pre).length 0 (v+plus keep w.length) (out++copied keep pre)
  rw [show 2*w.length+2=(w.length+1+w.length)+1 by omega,add_steps,add_steps,a]
  change steps _ _ _ (steps _ _ _ (stage 1 mid.length w.length (v+plus keep w.length) o) w.length) 1=_
  rw [b];exact c.trans (by rw [right,bytes])

end Paper7.CircuitLanguages.Preparation.Decoder.FieldsPass
#print axioms Paper7.CircuitLanguages.Preparation.Decoder.FieldsPass.passed
