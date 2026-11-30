import Paper7.NativeBooleanArithmetic

/-! A finite-alphabet, uniquely parsed file for the shared arithmetic
program. References are actual unary predecessor distances; the five
public constants in each macro are single-bit symbols. -/

namespace Paper7.NativeBoolean

inductive Kind where | add | sub | mul
  deriving DecidableEq

def Kind.make (k : Kind) (x y : ℕ) : Op:=match k with
  | .add=>.add x y | .sub=>.sub x y | .mul=>.mul x y

inductive Symbol where
  | tick | divider | literal (b : Bool) | finish (kind : Kind) | blank
  deriving DecidableEq

def binaryRecord (k : Kind) (x y : ℕ) : List Symbol:=
  List.replicate x .tick++[.divider]++(List.replicate y .tick++[.finish k])

def record : Op→List Symbol
  | .constant b=>[.literal b]
  | .add x y=>binaryRecord .add x y
  | .sub x y=>binaryRecord .sub x y
  | .mul x y=>binaryRecord .mul x y

def file (ops : List Op) : List Symbol:=ops.flatMap record

inductive Phase where | first (n : ℕ) | second (x n : ℕ)

def parse : Phase→List Symbol→Option (List Op)
  | .first n,[]=>if n=0 then some [] else none
  | .first n,.tick::xs=>parse (.first (n+1)) xs
  | .first n,.divider::xs=>parse (.second n 0) xs
  | .first n,.literal b::xs=>if n=0 then (parse (.first 0) xs).map (.constant b::·) else none
  | .second x n,.tick::xs=>parse (.second x (n+1)) xs
  | .second x n,.finish k::xs=>(parse (.first 0) xs).map (k.make x n::·)
  | _,_=>none

theorem first_ticks (n r : ℕ) (xs : List Symbol) :
    parse (.first r) (List.replicate n .tick++xs)=parse (.first (r+n)) xs := by
  induction n generalizing r with
  | zero=>simp
  | succ n ih=>rw [List.replicate_succ,List.cons_append,parse,ih];congr 2;omega

theorem second_ticks (x n r : ℕ) (xs : List Symbol) :
    parse (.second x r) (List.replicate n .tick++xs)=parse (.second x (r+n)) xs := by
  induction n generalizing r with
  | zero=>simp
  | succ n ih=>rw [List.replicate_succ,List.cons_append,parse,ih];congr 2;omega

theorem reads (ops : List Op) : parse (.first 0) (file ops)=some ops := by
  induction ops with
  | nil=>rfl
  | cons op ops ih=>
    change parse (.first 0) (record op++file ops)=_
    cases op <;>
      simp only [record,binaryRecord,List.append_assoc,List.cons_append,List.nil_append,
        first_ticks,Nat.zero_add,parse,second_ticks,ih,Option.map_some,Kind.make,if_true]

def tag : Symbol→Option (Fin 7)
  | .tick=>some 0 | .divider=>some 1
  | .literal false=>some 2 | .literal true=>some 3
  | .finish .add=>some 4 | .finish .sub=>some 5 | .finish .mul=>some 6
  | .blank=>none

def digits (s : Symbol) (j : Fin 7) : Bool:=decide (tag s=some j)

theorem blank_digits : digits .blank=fun _=>false := by funext i;rfl

theorem record_size (k : Kind) (x y : ℕ) : (record (k.make x y)).length=x+y+2 := by
  cases k <;> simp [Kind.make,record,binaryRecord] <;> omega

theorem expand_file_length (g : WordSimulation.MultiTape.RelativeSSA.Gate) :
    (file (expand g)).length=54*(g.x+g.y)+110 := by
  simp [file,expand,record,binaryRecord]
  omega

#print axioms reads
#print axioms expand_file_length

end Paper7.NativeBoolean
