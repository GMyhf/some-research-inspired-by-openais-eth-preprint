import Paper7.NativeDfsComparedFields
import Paper7.NativeDfsPolynomialBatch

/-! Polynomial ordinary file operations for a finite transition table.
Every branch reads an actual bit. The list primitives retain occupied zero
cells and supply the two blank tracks only when the cell list is empty. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile

abbrev Cell := Bool × Bool
def blank : Cell := (false,false)
def cell (a:Cell):Word := [a.1,a.2]
def cells (xs:List Cell):Word := xs.flatMap cell

theorem cells_cons (a:Cell) (xs:List Cell):cells (a::xs)=a.1::a.2::cells xs:=rfl
theorem cells_length (xs:List Cell):(cells xs).length=2*xs.length:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>simp only [cells_cons,List.length_cons,ih];omega

theorem head_tail (xs:List Cell) (h:xs≠[]):xs.headD blank::xs.tail=xs:=by
  cases xs with
  | nil=>exact False.elim (h rfl)
  | cons a xs=>rfl

theorem cell_head:Prints cells (fun xs=>cell (xs.headD blank)):=by
  have flag:Prints cells (fun xs=>[decide (xs=[])]):=by
    apply ((copy cells).ifEmpty (constant cells [true]) (constant cells [false])).congr
    intro xs;cases xs with
    | nil=>rfl
    | cons a xs=>simp only [cells_cons,List.length_cons,Nat.add_eq_zero,Nat.one_ne_zero,and_false,
        if_false,reduceCtorEq,decide_false]
  apply chooseOn cells (fun xs=>cell (xs.headD blank)) (fun xs=>decide (xs=[])) flag
  · apply (constant _ (cell blank)).congr
    intro x;have eq:x.val=[]:=of_decide_eq_true x.property
    change cell blank=cell (x.val.headD blank)
    rw [eq];rfl
  · let xs:=fun x:{xs:List Cell // decide (xs=[]) = false}=>x.val
    have nonempty (x:{xs:List Cell // decide (xs=[]) = false}):xs x≠[]:=of_decide_eq_false x.property
    have shape (x:{xs:List Cell // decide (xs=[]) = false}):cells (xs x)=
        ((xs x).headD blank).1::((xs x).headD blank).2::cells (xs x).tail:=by
      rw [←head_tail (xs x) (nonempty x)];rfl
    have one:=takeBit (fun x=>((xs x).headD blank).1)
      (fun x=>((xs x).headD blank).2::cells (xs x).tail)
    have two:Prints (fun x=>((xs x).headD blank).1::((xs x).headD blank).2::cells (xs x).tail)
        (fun x=>[((xs x).headD blank).2]):=
      (dropOne _ _).then_ (takeBit _ _)
    have out:=one.append two
    simpa only [Function.comp_def,←shape] using out

theorem cell_tail:Prints cells (fun xs=>cells xs.tail):=by
  have flag:Prints cells (fun xs=>[decide (xs=[])]):=by
    apply ((copy cells).ifEmpty (constant cells [true]) (constant cells [false])).congr
    intro xs;cases xs with
    | nil=>rfl
    | cons a xs=>simp only [cells_cons,List.length_cons,Nat.add_eq_zero,Nat.one_ne_zero,and_false,
        if_false,reduceCtorEq,decide_false]
  apply chooseOn cells (fun xs=>cells xs.tail) (fun xs=>decide (xs=[])) flag
  · apply (constant _ []).congr
    intro x;have eq:x.val=[]:=of_decide_eq_true x.property
    change []=cells x.val.tail
    rw [eq];rfl
  · let xs:=fun x:{xs:List Cell // decide (xs=[]) = false}=>x.val
    have nonempty (x:{xs:List Cell // decide (xs=[]) = false}):xs x≠[]:=of_decide_eq_false x.property
    have shape (x:{xs:List Cell // decide (xs=[]) = false}):cells (xs x)=
        ((xs x).headD blank).1::((xs x).headD blank).2::cells (xs x).tail:=by
      rw [←head_tail (xs x) (nonempty x)];rfl
    have out:Prints (fun x=>((xs x).headD blank).1::((xs x).headD blank).2::cells (xs x).tail)
        (fun x=>cells (xs x).tail):=(dropOne _ _).then_ (dropOne _ _)
    simpa only [Function.comp_def,←shape] using out

def words : {n:ℕ}→(Fin n→Word)→Word
  | 0,_=>[]
  | _+1,f=>pair (f 0) (words (fun j=>f j.succ))

theorem words_read {α:Type u} (f:α→Fin n→Word) (i:Fin n):
    Prints (fun x=>words (f x)) (fun x=>f x i):=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact fst_ _ _
    · exact (snd_ _ _).then_ (ih (fun x j=>f x j.succ) j)

theorem words_write {α:Type u} (s:α→Word) (f:α→Fin n→Word)
    (written:∀i,Prints s (fun x=>f x i)):Prints s (fun x=>words (f x)):=by
  induction n with
  | zero=>exact constant s []
  | succ n ih=>exact (written 0).both (ih (fun x j=>f x j.succ) (fun j=>written j.succ))

theorem bit_read {α:Type u} (f:α→Fin n→Bool) (i:Fin n):
    Prints (fun x=>List.ofFn (f x)) (fun x=>[f x i]):=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa only [List.ofFn_succ] using takeBit (fun x=>f x 0) (fun x=>List.ofFn (fun j=>f x j.succ))
    · have h:Prints (fun x=>f x 0::List.ofFn (fun j=>f x j.succ))
          (fun x=>[f x j.succ]):=(dropOne _ _).then_ (ih (fun x j=>f x j.succ) j)
      simpa only [List.ofFn_succ] using h

theorem finite_choice {α:Type u} (s:α→Word) (bits:α→Fin n→Bool)
    (out:(Fin n→Bool)→α→Word) (read:∀i,Prints s (fun x=>[bits x i]))
    (branch:∀v,Prints s (out v)):Prints s (fun x=>out (bits x) x):=by
  induction n with
  | zero=>
    apply (branch Fin.elim0).congr
    intro x;have eq:bits x=Fin.elim0:=funext (fun i=>Fin.elim0 i)
    rw [eq]
  | succ n ih=>
    have yes:=ih (fun x j=>bits x j.succ) (fun v=>out (Fin.cons true v))
      (fun j=>read j.succ) (fun v=>branch (Fin.cons true v))
    have no:=ih (fun x j=>bits x j.succ) (fun v=>out (Fin.cons false v))
      (fun j=>read j.succ) (fun v=>branch (Fin.cons false v))
    apply (choose (read 0) yes no).congr
    intro x;cases e:bits x 0 <;> simp only [if_false,if_true,Bool.false_eq_true]
    all_goals congr 1;funext j;refine Fin.cases ?_ (fun k=>?_) j <;> simp only [Fin.cons_zero,Fin.cons_succ,e]

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.cell_head
#print axioms Paper7.CircuitRace.cell_tail
#print axioms Paper7.CircuitRace.finite_choice
