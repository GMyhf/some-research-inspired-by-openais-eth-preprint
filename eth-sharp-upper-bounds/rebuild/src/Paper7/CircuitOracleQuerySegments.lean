import Paper7.CircuitOracleCompactPairFile
import Paper7.CircuitOracleCompactLift

/-! A finite file layout of literal bits, a repeated bit, and slices of the
data tape. Bounded counter coordinates select real Boolean records. -/
namespace Paper7.CircuitLanguages.Relativized.QuerySegments
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

def before (i n : Term k) (yes no : Formula k):Formula k:=.branch (n.minus i) (.constant 0) no yes
theorem before_value (i n : Term k) (yes no : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (before i n yes no).value v m=if i.eval v<n.eval v then yes.value v m else no.value v m:=by
  rw [before,UniformTableau.branch_value];simp only [Term.minus,Term.eval,Bin.eval];split_ifs <;>first | rfl | omega

def literal (s : List Bool) (i : Term k):Formula k:=match s with
  | []=>.fixed false | b::bs=>.branch i (.constant 0) (.fixed b) (literal bs (i.minus (.constant 1)))
theorem lit_value (s : List Bool) (i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (literal s i).value v m=(s[i.eval v]?).getD false:=by
  induction s generalizing i with
  | nil=>rfl
  | cons b bs ih=>
    rw [literal,UniformTableau.branch_value,ih]
    cases ni:i.eval v with
    | zero=>simp [Term.eval];rfl
    | succ j=>simp [Term.minus,Term.eval,Bin.eval,ni]

inductive Part (d : ℕ) where
  | lit (bs : List Bool)
  | fill (bit : Bool) (size : Term d)
  | slice (start size : Term d)

def Part.size : Part d→Term d
  | .lit bs=>.constant bs.length | .fill _ n=>n | .slice _ n=>n

def Part.word (v : Fin d→ℕ) (m : ℤ→Bool):Part d→List Bool
  | .lit s=>s | .fill b n=>List.replicate (n.eval v) b
  | .slice start n=>List.ofFn (fun i : Fin (n.eval v)=>m ((start.eval v+i.val:ℕ):ℤ))

def Part.digit (i : Term d):Part d→Formula d
  | .lit s=>literal s i | .fill b _=>.fixed b | .slice p _=>.bit (p.plus i)

theorem size_value (p : Part d) (v : Fin d→ℕ) (m : ℤ→Bool):(p.word v m).length=p.size.eval v:=by cases p <;>simp [Part.size,Part.word,Term.eval]
theorem digit_value (p : Part d) (i : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (low:i.eval v<p.size.eval v):
    (p.digit i).value v m=((p.word v m)[i.eval v]?).getD false:=by
  cases p with
  | lit s=>exact lit_value ..
  | fill b n=>have hi:i.eval v<n.eval v:=low
              simp [Part.digit,Formula.value,Formula.tree,Expr.value,Part.word,hi]
  | slice p n=>
    have idx:i.eval v<n.eval v:=low
    simp [Part.digit,Formula.value,Formula.tree,Expr.value,Term.plus,Term.eval,Bin.eval,Part.word,idx]

def size : List (Part d)→Term d
  | []=>.constant 0 | p::ps=>p.size.plus (size ps)
def read (ps : List (Part d)) (i : Term d):Formula d:=match ps with
  | []=>.fixed false | p::tail=>before i p.size (p.digit i) (read tail (i.minus p.size))

theorem length (ps : List (Part d)) (v : Fin d→ℕ) (m : ℤ→Bool):(ps.flatMap (Part.word v m)).length=(size ps).eval v:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp only [List.flatMap_cons,List.length_append,size,Term.plus,Term.eval,Bin.eval,size_value,ih]
theorem read_value (ps : List (Part d)) (i : Term d) (v : Fin d→ℕ) (m : ℤ→Bool):
    (read ps i).value v m=((ps.flatMap (Part.word v m))[i.eval v]?).getD false:=by
  induction ps generalizing i with
  | nil=>rfl
  | cons p ps ih=>
    rw [read,before_value,List.flatMap_cons]
    by_cases low:i.eval v<p.size.eval v
    · rw [if_pos low,digit_value _ _ _ _ low,List.getElem?_append_left (by rw [size_value];exact low)]
    · rw [if_neg low,ih,List.getElem?_append_right (by rw [size_value];omega),size_value];rfl

end Paper7.CircuitLanguages.Relativized.QuerySegments
#print axioms Paper7.CircuitLanguages.Relativized.QuerySegments.read_value



