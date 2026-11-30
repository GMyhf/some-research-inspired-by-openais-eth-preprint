import Paper7.CircuitOracleGateSize

/-! Expand the original general circuit serializer on its single
oracle gate. The input constants are interleaved with their constant
tags and the free wire addresses run from zero through w-1. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
open Gates

def constant (b : Bool) : Word := [false,b]
def wire (B j : ℕ) : Word := true::CircuitEncoding.Code.field B j
def pointers (B j h : ℕ) : Word := (List.ofFn (fun i : Fin h=>wire B (j+i.val))).flatten

theorem pointers_zero (B j : ℕ) : pointers B j 0=[] := rfl

theorem pointers_succ (B j h : ℕ) : pointers B j (h+1)=wire B j++pointers B (j+1) h := by
  simp only [pointers,List.ofFn_succ,List.flatten_cons,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 3
  funext i
  congr 1
  omega

def opening (w B : ℕ) : Word := Fields.unary B++(CircuitEncoding.Code.field B w++
  (CircuitEncoding.Code.field B 1++[true]))
def portPrefix (n w : ℕ) : Word := Fields.unary (2*n+2+w)++(constant false++
  ((List.replicate n true).flatMap constant++constant false))
def bytes (x : Word) (w B : ℕ) : Word := opening w B++(portPrefix x.length w++
  (x.flatMap constant++(pointers B 0 w++CircuitEncoding.Code.field B w)))

theorem original (x : Word) (w : ℕ) : File.write (one x w)=bytes x w (CircuitEncoding.Code.width w 1) := by
  let B := CircuitEncoding.Code.width w 1
  have count : (rawPorts x w).length=2*x.length+2+w := by simp [rawPorts,header_size];omega
  have remote : ((List.finRange w).map (fun i : Fin w=> (Sum.inr (Sum.inl i) : Arg w 0))).flatMap (File.arg B)=
      pointers B 0 w := by
    simp only [List.finRange,List.flatMap,List.map_ofFn,
      pointers,Nat.zero_add]
    rfl
  have args : (rawPorts x w).flatMap (File.arg B)=(false::header x).flatMap constant++pointers B 0 w := by
    rw [rawPorts,List.flatMap_append,remote,List.flatMap_map]
    rfl
  simp only [File.write,one,File.records,File.gate,List.append_nil]
  rw [count,args]
  simp [bytes,opening,portPrefix,header,Fields.unary,constant,List.append_assoc,CircuitEncoding.Code.address,B]

end Paper7.CircuitLanguages.Relativized.Counter.GatePrinter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.GatePrinter.original
