import Paper7.CircuitEncodingLength
import Paper7.CircuitEncodingEnumeration

/-! Original-file decision and exact count. The unused-coordinate factor
is written as actual trailing binary zeroes only for a positive count.
The decision procedure never constructs these potentially long outputs. -/

namespace Paper7.CircuitEncoding.Code
open SharedCircuit FiniteThreshold Enumeration

def value : List Bool→ℕ
  | [] => 0
  | b::bs => b.toNat*2^bs.length+value bs

theorem value_ofFn (k : ℕ) (b : Fin k→Bool) : value (List.ofFn b)=FiniteThreshold.number b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ]
    simp only [value,List.length_ofFn,ih,FiniteThreshold.number]
    cases b 0 <;> simp

theorem value_append (s t : List Bool) : value (s++t)=value s*2^t.length+value t := by
  induction s with
  | nil => simp [value]
  | cons b bs ih => simp only [List.cons_append,value,List.length_append,pow_add,ih]; ring

theorem zeroes (d : ℕ) : value (List.replicate d false)=0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ,value,ih]

def output (a d : ℕ) : List Bool :=
  if a=0 then [false] else field (a.log2+1) a++List.replicate d false

theorem output_exact (a d : ℕ) : value (output a d)=a*2^d ∧
    (output a d).length=if a=0 then 1 else a.log2+1+d := by
  by_cases z : a=0
  · simp [output,z,value]
  · rw [output,if_neg z,if_neg z,value_append,zeroes,List.length_append,field_length,List.length_replicate]
    have h : value (field (a.log2+1) a)=a := (value_ofFn _ _).trans (number_digits _ _ Nat.lt_log2_self)
    rw [h,add_zero]
    exact ⟨rfl,rfl⟩

def decision (bits : List Bool) : Option Bool := do
  let c ← read bits
  return decide (0<(scan c.2).yes)

def countFile (bits : List Bool) : Option (List Bool) := do
  let c ← read bits
  return output (scan c.2).yes (c.1-(used c.2).length)

theorem original_files (c : Circuit (Fin w)) :
    (decision (write c)=some true ↔ ∃x,c.eval x=true) ∧
    countFile (write c)=some (output (scan c).yes (w-(used c).length)) ∧
    value (output (scan c).yes (w-(used c).length))=Nat.card (accepting c) := by
  classical
  obtain ⟨small,count,_⟩ := scan_exact c
  refine ⟨?_,by simp [countFile,read_exact],(output_exact ..).1.trans count⟩
  rw [satisfiable_iff c]
  rw [decision,read_exact]
  change (some (decide (0<(scan c).yes))=some true) ↔ _
  rw [Option.some.injEq,decide_eq_true_eq,small,Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨z⟩,_⟩; exact ⟨z.val,z.property⟩
  · rintro ⟨z,h⟩; exact ⟨⟨⟨z,h⟩⟩,inferInstance⟩

theorem enumeration_bound (c : Circuit (Fin w)) :
    let S := (write c).length
    (scan c).calls≤2^(8*(S+2)/scale S) ∧
    (scan c).work≤2^(8*(S+2)/scale S)*(20*(S+1)^2) ∧ (scan c).depth≤2*S+2 := by
  let S := (write c).length
  have fee := paid c
  have g : c.gates≤S := (Nat.le_mul_of_pos_right c.gates (by unfold scale; omega)).trans fee
  obtain ⟨coords,compactG,_⟩ := compact_exact c (fun _ => false)
  obtain ⟨_,_,cost,calls,depth⟩ := scan_exact c
  have bits := Nat.pow_le_pow_right (by decide : 0<2) (actual_exponent c)
  have unit : price (used c).length (compact c).gates≤20*(S+1)^2 := by
    have h : (used c).length≤2*S+1 := by omega
    have side : (compact c).gates≤S := compactG.trans g
    have h1 : 2*((used c).length+(compact c).gates)+5≤2*((2*S+1)+S)+5 := by omega
    have charge := Nat.mul_le_mul side h1
    unfold price
    nlinarith only [charge,h,side]
  exact ⟨calls.trans_le bits,cost.trans (Nat.mul_le_mul bits unit),by omega⟩

end Paper7.CircuitEncoding.Code
#print axioms Paper7.CircuitEncoding.Code.original_files
#print axioms Paper7.CircuitEncoding.Code.enumeration_bound
