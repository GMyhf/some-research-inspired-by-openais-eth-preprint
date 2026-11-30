import Paper7.AlgebraPermissionUniversalPascalFence
import Paper7.AlgebraPermissionUniversalSignedRunner

/-! A single fixed ordinary multitape machine reads the actual query
bits, computes the composite public modulus from its dimensions, then
performs the signed divide/restore calculation on the requested bits.
The modulus and quotient are never supplied as unpriced side data. -/
namespace Paper7.PermissionUniversalPostprocess
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionUniversalPascal PermissionUniversalSignedDigits PermissionUniversalDecode

def wordBits (a:ℕ):ℕ:=2*2^a+1
def raw (a:ℕ):ℕ:=rawAt (wordBits a) (2^a-1) (2^a)
def acc (a p:ℕ):ℕ:=raw a+p

@[irreducible] def family:Family 5:=
  let w:Term 5:=.var 0
  let C:Term 5:=.var 1
  let S:Term 5:=.var 2
  let p:Term 5:=.var 3
  let n:Term 5:=.var 4
  let W:=w.plus (.constant 1)
  let z:=address w C (inc S) (.constant 0)
  let q:=z.plus W
  let f:=(z.plus ((Term.constant 3).times W)).plus (.constant 4)
  let a:=f.plus p
  let d:=a.plus W
  .seq (.seq (publicGrid w C S) (finalCode w C S)) (PermissionUniversalSignedRunner.template w a f q d n)

def dims (a p n:ℕ):Fin 5→ℕ:=![wordBits a,2^a-1,2^a,p,n]

theorem emitted (a p n:ℕ):
    family.rows (dims a p n)=
    (grid (wordBits a) (2^a-1) (2^a) (2^a)++finish (wordBits a) (2^a-1) (2^a))++
    PermissionUniversalSignedRunner.code (wordBits a) (acc a p) (raw a) (scratch (wordBits a) (2^a-1) (2^a)+(wordBits a+1))
      (acc a p+(wordBits a+1)) n:=by
  rw [family,Family.rows,Family.rows,public_rows,final_rows,PermissionUniversalSignedRunner.generated]
  simp only [address_eval,inc_eval,Term.plus,Term.eval,Bin.eval,Term.times_value]
  rfl

def Input (m:ℤ→Bool) (a p:ℕ) (z:Word p):Prop:=∀i:Fin p,m (raw a+i.val:ℕ)=z.val.testBit (p-1-i.val)

theorem value (a k n:ℕ) (z:Word (k+n+1)) (m:ℤ→Bool) (bits:Input m a (k+n+1) z) (strict:z.val≠2^(k+n)):
    view (rows 0 m (family.rows (dims a (k+n+1) n))) (acc a (k+n+1)) (wordBits a+1)=
      BitStream.low (wordBits a+1) (PermissionUniversalDecode.read a k (k+n+1) z).toNat []:=by
  let w:=wordBits a
  let C:=2^a-1
  let S:=2^a
  let v:=rows 0 m (grid w C S S++finish w C S)
  let b:=scratch w C S+(w+1)
  have available:view v b (w+1)=BitStream.low (w+1) (modulus a) []:=by
    apply (output w C S m).trans
    congr 1
    change (2^a+(2^a-1)).choose (2^a)+1=(2^(a+1)-1).choose (2^a)+1
    rw [pow_succ];have:=Nat.two_pow_pos a;congr 2;omega
  have same (i:ℕ):v (raw a+i:ℕ)=m (raw a+i:ℕ):=raw_survives w C S _ m (by change raw a≤raw a+i;omega)
  have top_:v (raw a)=z.val.testBit (k+n):=by
    simpa using (same 0).trans (bits 0)
  have other (i:ℕ) (hi:i<n):v (raw a+1+i:ℕ)=incoming z.val k n i:=by
    have e:=bits ⟨1+i,by omega⟩
    rw [Nat.add_assoc,same];convert e using 1
    unfold incoming;congr 1;change k+n-1-i=k+n+1-1-(1+i);omega
  have hq:0<modulus a:=by dsimp [modulus];omega
  have room:2*modulus a≤2^w:=by
    have h:=(PermissionUniversalDecode.sizes a).2
    dsimp [w,wordBits,modulus];rw [pow_succ];omega
  have pos:b+(w+1)≤acc a (k+n+1):=by dsimp [b,acc,raw,rawAt,w,C,S];omega
  rw [emitted,rows_append]
  exact PermissionUniversalSignedRunner.value w (acc a (k+n+1)) (raw a) b _ k n _ v z le_rfl pos
    (by dsimp [acc];omega) hq room strict available top_ other

theorem physical:∃C e:ℕ,∀(a k n:ℕ) (z:Word (k+n+1)) (m:ℤ→Bool),Input m a (k+n+1) z → z.val≠2^(k+n) →
    ∃t:ℕ,t≤C*(2*2^a+(k+n+1)+3)^e ∧
      let R:=run family.machine (family.boot (dims a (k+n+1) n) m) t
      let tape:=(RecordSource.Physical.Producer.rear (5+family.recordPrinter.scratch)).slot 3
      view (fun j=>R.tape tape j 0) (acc a (k+n+1)) (wordBits a+1)=
        BitStream.low (wordBits a+1) (PermissionUniversalDecode.read a k (k+n+1) z).toNat [] ∧
      family.machine.table[WordSimulation.MultiTape.code (read R)]=none:=by
  obtain ⟨C,e,go⟩:=family.physical
  refine ⟨C,e,?_⟩;intro a k n z m bits strict
  have bounded (i:Fin 5):dims a (k+n+1) n i≤2*2^a+(k+n+1)+2:=by fin_cases i <;> dsimp [dims,wordBits] <;> omega
  obtain ⟨t,ht,mem,halt⟩:=go _ _ bounded m
  refine ⟨t,ht,?_,halt⟩
  rw [show (fun j=>(run family.machine (family.boot (dims a (k+n+1) n) m) t).tape
    ((RecordSource.Physical.Producer.rear (5+family.recordPrinter.scratch)).slot 3) j 0)=rows 0 m (family.rows (dims a (k+n+1) n)) from funext mem]
  exact value a k n z m bits strict

#print axioms value
#print axioms physical
end Paper7.PermissionUniversalPostprocess
