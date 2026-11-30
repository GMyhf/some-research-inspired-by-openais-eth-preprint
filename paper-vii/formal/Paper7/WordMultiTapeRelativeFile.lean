import Paper7.WordMultiTapeRelativeSSA

/-! A self-delimiting stream carries both predecessor distances and
the actual gate operation. Decoding the stream recovers every gate. -/
namespace Paper7.WordSimulation.MultiTape.RelativeSSA

inductive Sym where | tick | divider | finish (lut : Fin 16) | blank
  deriving DecidableEq

def record (g : Gate):=List.replicate g.x Sym.tick++[Sym.divider]++(List.replicate g.y Sym.tick++[.finish g.lut])
def file (gs : List Gate):=gs.flatMap record
inductive Phase where | first (n : ℕ) | second (x n : ℕ)

def parse : Phase→List Sym→Option (List Gate)
  | .first n,[]=>if n=0 then some [] else none
  | .first n,.tick::xs=>parse (.first (n+1)) xs
  | .first n,.divider::xs=>parse (.second n 0) xs
  | .second x n,.tick::xs=>parse (.second x (n+1)) xs
  | .second x n,.finish op::xs=>(parse (.first 0) xs).map (⟨x,n,op⟩::·)
  | _,_=>none

theorem first_ticks (n r : ℕ) (xs : List Sym):parse (.first r) (List.replicate n .tick++xs)=parse (.first (r+n)) xs:=by
  induction n generalizing r with
  | zero=>simp
  | succ n ih=>rw [List.replicate_succ,List.cons_append,parse,ih];congr 2;omega

theorem second_ticks (x n r : ℕ) (xs : List Sym):parse (.second x r) (List.replicate n .tick++xs)=parse (.second x (r+n)) xs:=by
  induction n generalizing r with
  | zero=>simp
  | succ n ih=>rw [List.replicate_succ,List.cons_append,parse,ih];congr 2;omega

theorem reads (gs : List Gate) : parse (.first 0) (file gs)=some gs:=by
  induction gs with
  | nil=>rfl
  | cons g gs ih=>
    change parse (.first 0) (record g++file gs)=_
    simp only [record,List.append_assoc,List.cons_append,List.nil_append,first_ticks,Nat.zero_add,parse,second_ticks,ih,Option.map_some]

def tag : Sym→Option (Fin 18)
  | .tick=>some 0 | .divider=>some 1 | .finish op=>some ⟨2+op.val,by have:=op.isLt;omega⟩ | .blank=>none
def digits (s : Sym) (j : Fin 18):=decide (tag s=some j)
theorem blank_digits : digits .blank=fun _=>false:=by funext i;rfl

end Paper7.WordSimulation.MultiTape.RelativeSSA
#print axioms Paper7.WordSimulation.MultiTape.RelativeSSA.reads
