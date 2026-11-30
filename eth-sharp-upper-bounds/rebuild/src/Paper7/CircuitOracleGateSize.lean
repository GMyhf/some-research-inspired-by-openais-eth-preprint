import Paper7.CircuitOracleGateFile
import Paper7.CircuitOracleUniqueness

/-! Exact length of the original one-oracle-gate row instance.
Every ordered input symbol appears physically in its file. -/

namespace Paper7.CircuitLanguages.Relativized.Gates.File

private theorem constant_length (xs : List I) (f : I→Word) (L : ℕ)
    (len : ∀i,(f i).length=L) : (xs.flatMap f).length=xs.length*L := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,len,Nat.succ_mul,Nat.add_comm]

theorem argument_bytes (x : Word) (w B : ℕ) :
    ((rawPorts x w).flatMap (arg B)).length=2*(2*x.length+2)+w*(B+1) := by
  rw [rawPorts,List.flatMap_append,List.length_append,List.flatMap_map,List.flatMap_map]
  rw [constant_length _ _ 2 (fun _ => rfl)]
  rw [constant_length _ _ (B+1) (fun _ => by simp [arg,CircuitEncoding.Code.field_length])]
  simp [header_size]
  omega

theorem gate_size (x : Word) (w : ℕ) :
    (write (one x w)).length=6*x.length+w*(CircuitEncoding.Code.width w 1+2)+4*CircuitEncoding.Code.width w 1+9 := by
  have ports : (rawPorts x w).length=2*x.length+2+w := by simp [rawPorts,header_size]; omega
  simp only [write,one,records,gate,List.length_append,List.length_cons,Fields.unary,List.length_replicate,
    List.length_nil,CircuitEncoding.Code.field_length,List.append_nil,argument_bytes,ports]
  ring

theorem cubic (x : Word) (w : ℕ) (large : 16≤w) (room : x.length≤w^2) :
    (write (one x w)).length≤w^3 := by
  rw [gate_size]
  let B := CircuitEncoding.Code.width w 1
  have cost : B≤w+4 := by
    unfold B CircuitEncoding.Code.width
    have h := Nat.log2_le_self (w+1+2)
    omega
  have p := Nat.mul_le_mul_left w (Nat.add_le_add_right cost 2)
  have k := Nat.mul_le_mul_left (w^2) large
  have k' := Nat.mul_le_mul_left w large
  nlinarith only [room,p,k,k',cost,large]

theorem linear_log (x : Word) (w : ℕ) (room : w≤x.length) :
    (write (one x w)).length≤16*(x.length+2)*(1+(x.length+3).log2) := by
  rw [gate_size]
  have log' : CircuitEncoding.Code.width w 1≤1+(x.length+3).log2 := by
    have h : (w+1+2).log2≤(x.length+3).log2 := (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
    unfold CircuitEncoding.Code.width
    omega
  have a := Nat.mul_le_mul room (Nat.add_le_add_right log' 2)
  nlinarith only [a,log',Nat.zero_le (x.length*(x.length+3).log2)]

theorem promised {P : Scheme} (R : Stage.Regime P) (x : ReductionLanguages.Input) (a b : Fin w→Bool)
    (ha : (one (List.ofFn x.2) w).value (P.oracle R.full) a=true)
    (hb : (one (List.ofFn x.2) w).value (P.oracle R.full) b=true) : a=b := by
  rw [one_gate] at ha hb
  exact Stage.unambiguous R x a b ha hb

end Paper7.CircuitLanguages.Relativized.Gates.File
#print axioms Paper7.CircuitLanguages.Relativized.Gates.File.gate_size
#print axioms Paper7.CircuitLanguages.Relativized.Gates.File.cubic
#print axioms Paper7.CircuitLanguages.Relativized.Gates.File.promised
