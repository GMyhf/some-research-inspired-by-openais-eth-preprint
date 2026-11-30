import Paper7.AlgebraPermissionUniversalPascalTemplate
import Paper7.AlgebraPermissionUniversalDecode

/-! From public unary dimensions, one fixed ordinary multitape machine
writes the exact binary composite modulus and halts in polynomially
many steps. The initial bit memory is arbitrary. -/
namespace Paper7.PermissionUniversalPascal
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter PermissionUniversalRight

def finish (w C S:ℕ):List Row:=
  let d:=scratch w C S
  one w d++addRows (w+1) (addr w C S C) d (d+(w+1)) (d+2*(w+1)) false

def finalCode (w C S:Term k):Family k:=
  let d:=address w C (inc S) (.constant 0)
  .seq (single w d) (addTemplate (inc w) (address w C S C) d (d.plus (inc w))
    (d.plus ((Term.constant 2).times (inc w))) false)

theorem final_rows (w C S:Term k) (v:Fin k→ℕ):(finalCode w C S).rows v=finish (w.eval v) (C.eval v) (S.eval v):=by
  simp only [finalCode,Family.rows,single_rows,add_template,address_eval,inc_eval,Term.plus,Term.eval,Bin.eval,Term.times_value,finish,scratch]

theorem output (w C S:ℕ) (m:ℤ→Bool):
    view (rows 0 m (grid w C S S++finish w C S)) (scratch w C S+(w+1)) (w+1)=BitStream.low (w+1) (num S C+1) []:=by
  let d:=scratch w C S
  let live:=rows 0 m (grid w C S S)
  let ws:=rows 0 live (one w d)
  have ha:addr w C S C+(w+1)≤d:=before w C S C le_rfl
  have old:view ws (addr w C S C) (w+1)=BitStream.low (w+1) (num S C) []:=
    (keep live ws d _ _ (one_old w d live) ha).trans (grid_value w C S S m le_rfl C le_rfl)
  have yes:=one_value w d live
  have add:=add_value (w+1) (addr w C S C) d (d+(w+1)) (d+2*(w+1)) (num S C) 1 ws false (by omega) le_rfl (by omega) old yes
  simp only [finish,rows_append,BitStream.digit,Bool.false_eq_true,if_false,Nat.add_zero,ws,live,d] at add ⊢
  exact add

@[irreducible] def family:Family 3:=
  .seq (publicGrid (.var 0) (.var 1) (.var 2)) (finalCode (.var 0) (.var 1) (.var 2))

def dimensions (a:ℕ):Fin 3→ℕ:=![2*2^a,2^a-1,2^a]
def outputAt (a:ℕ):ℕ:=scratch (2*2^a) (2^a-1) (2^a)+(2*2^a+1)

theorem modulus_bits (a:ℕ) (m:ℤ→Bool):
    view (rows 0 m (family.rows (dimensions a))) (outputAt a) (2*2^a+1)=
      BitStream.low (2*2^a+1) (PermissionUniversalDecode.modulus a) []:=by
  rw [family,Family.rows,public_rows,final_rows]
  change view (rows 0 m (grid (2*2^a) (2^a-1) (2^a) (2^a)++finish (2*2^a) (2^a-1) (2^a))) _ _=_
  rw [outputAt,output]
  congr 1
  change (2^a+(2^a-1)).choose (2^a)+1=(2^(a+1)-1).choose (2^a)+1
  rw [pow_succ];have:=Nat.two_pow_pos a;congr 2;omega

theorem physical:∃C e:ℕ,∀(a:ℕ) (m:ℤ→Bool),∃t:ℕ,t≤C*(2*2^a+1)^e ∧
    let F:=family
    let R:=run F.machine (F.boot (dimensions a) m) t
    let tape:=(RecordSource.Physical.Producer.rear (3+F.recordPrinter.scratch)).slot 3
    view (fun j=>R.tape tape j 0) (outputAt a) (2*2^a+1)=BitStream.low (2*2^a+1) (PermissionUniversalDecode.modulus a) [] ∧
    F.machine.table[code (read R)]=none ∧ PermissionUniversalDecode.modulus a<2^(2*2^a+1):=by
  obtain ⟨C,e,go⟩:=family.physical
  refine ⟨C,e,?_⟩;intro a m
  have bounds (i:Fin 3):dimensions a i≤2*2^a:=by fin_cases i <;> dsimp [dimensions] <;> omega
  obtain ⟨t,ht,mem,halt⟩:=go (dimensions a) (2*2^a) bounds m
  refine ⟨t,ht,?_,halt,?_⟩
  · rw [show (fun j=>(run family.machine (family.boot (dimensions a) m) t).tape
      ((RecordSource.Physical.Producer.rear (3+family.recordPrinter.scratch)).slot 3) j 0)=rows 0 m (family.rows (dimensions a)) from funext mem]
    exact modulus_bits a m
  · have hi:=(PermissionUniversalDecode.sizes a).2
    dsimp [PermissionUniversalDecode.modulus];rw [pow_succ];have:=Nat.two_pow_pos (2*2^a);omega

#print axioms output
#print axioms physical
end Paper7.PermissionUniversalPascal
