import Paper7.NativeBinaryArithmeticCall

/-! A fully finite arithmetic file with public, fixed-width records.
Predecessors are absolute register indices. Literal fields carry the
actual w-bit residue and exist in every record. -/
namespace Paper7.NativeArithmeticFile
open FinitePrecision

structure Instruction (w : ℕ) where
  kind : Fin 4
  first : ℕ
  second : ℕ
  literal : Word w

def Instruction.value (p : Instruction w) (s : ℕ→Word w) : Word w:=
  NativeBinary.opValue p.kind p.literal (s p.first) (s p.second)

def run : ℕ→List (Instruction w)→(ℕ→Word w)→ℕ→Word w
  | _,[],s=>s
  | base,p::ps,s=>run (base+1) ps (Function.update s base (p.value s))

def Valid (base : ℕ) : List (Instruction w)→Prop
  | []=>True
  | p::ps=>p.first<base ∧ p.second<base ∧ Valid (base+1) ps

def span (w count : ℕ) := 4+2*count+w

def Instruction.bits (count : ℕ) (p : Instruction w) : List Bool:=
  List.ofFn (fun i : Fin 4=>decide (i.val=p.kind.val))++
  List.ofFn (fun i : Fin count=>decide (i.val=p.first))++
  List.ofFn (fun i : Fin count=>decide (i.val=p.second))++NativeBinary.encode w p.literal

def file (count : ℕ) (ps : List (Instruction w)) := ps.flatMap (Instruction.bits count)

theorem record_length (count : ℕ) (p : Instruction w) : (p.bits count).length=span w count := by
  simp only [Instruction.bits,List.length_append,List.length_ofFn,NativeBinary.encode,BitStream.low_length,List.length_nil]
  dsimp [span]
  omega

theorem file_length (count : ℕ) (ps : List (Instruction w)) : (file count ps).length=ps.length*span w count := by
  induction ps with
  | nil=>simp [file]
  | cons p ps ih=>
    simp only [file,List.flatMap_cons,List.length_append,record_length,List.length_cons] at *
    rw [ih,Nat.add_mul,one_mul]
    omega

theorem run_old (base : ℕ) (ps : List (Instruction w)) (s : ℕ→Word w) (j : ℕ) (hj : j<base) :
    run base ps s j=s j := by
  induction ps generalizing base s with
  | nil=>rfl
  | cons p ps ih=>
    rw [run,ih (base+1) _ (by omega),Function.update_of_ne (by omega)]

#print axioms file_length
#print axioms run_old
end Paper7.NativeArithmeticFile
