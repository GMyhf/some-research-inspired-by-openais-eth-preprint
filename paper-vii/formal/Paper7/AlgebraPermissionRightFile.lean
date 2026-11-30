import Paper7.AlgebraPermissionUniversalPostOriginal
import Paper7.AlgebraPermissionLucasFile
import Paper7.WordMultiTapeFamilyWindow
import Paper7.NativePublicBinaryField

/-! Boot the complete Pascal and signed quotient routine on the actual
ordinary reply bits. The only header fields are mesh size, precision,
power-of-two exponent and output length. -/
namespace Paper7.PermissionRightFile
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  CircuitLanguages Preparation ReductionLanguages PermissionUniversalPascal
abbrev T:=Term 4
def mesh:T:=.var 0
def prec:T:=.var 1
def exponent:T:=.var 2
def vars:T:=.var 3
def dims (L p k n:ℕ):Fin 4→ℕ:=![L,p,k,n]
def wide:T:=(mesh.times (.constant 2)).plus (.constant 1)
def args:Fin 5→T:=![wide,mesh.minus (.constant 1),mesh,prec,(prec.minus (.constant 1)).minus exponent]
def raw:T:=let z:=address wide (mesh.minus (.constant 1)) (inc mesh) (.constant 0)
  (z.plus ((Term.constant 3).times (inc wide))).plus (.constant 4)
def output:T:=prec.plus (raw.plus prec)
def file:Family 4:=.seq (copyTemplate prec (.constant 0) (prec.plus raw))
  (Family.Window.place PermissionUniversalPostprocess.family args prec)
def digits {p:ℕ} (z:Word p):List Bool:=List.ofFn (fun i:Fin p=>z.val.testBit (p-1-i.val))
def input (a p k n:ℕ) (z:Word p):Input:=RawFamily.binarySource (by decide:4≤252) (dims (2^a) p k n) (digits z)
theorem canonical {p:ℕ} (z:Word p):digits z=(encode p z).reverse:=by
  rw [encode,low_digits,NativePublicBinary.reverse_ofFn]
  apply congrArg List.ofFn;funext i;apply congrArg z.val.testBit;simp only [Fin.rev];omega
theorem raw_value (a p k n:ℕ):raw.eval (dims (2^a) p k n)=PermissionUniversalPostprocess.raw a:=by
  unfold raw PermissionUniversalPostprocess.raw rawAt scratch
  simp only [address_eval,Term.times_value,inc_eval,Term.plus,Term.minus,Term.eval,Bin.eval]
  congr 1
  all_goals simp [wide,mesh,dims,Term.plus,Term.eval,Bin.eval,Term.times_value,PermissionUniversalPostprocess.wordBits,Nat.mul_comm]

theorem computed (a k j n:ℕ) (z:Word (k+j+1)) (small:2*z.valMinAbs.natAbs<2^(k+j+1))
    (fit:n+1≤PermissionUniversalPostprocess.wordBits a+1):
    let p:=k+j+1
    let v:=dims (2^a) p k n
    view (rows 0 (memory (digits z)) (file.rows v)) (output.eval v) (n+1)=
      BitStream.low (n+1) (PermissionUniversalDecode.read a k p z).toNat []:=by
  let p:=k+j+1;let v:=dims (2^a) p k n;let a₀:=PermissionUniversalPostprocess.raw a
  let m:=memory (digits z)
  let t:=rows 0 m (copyRows p 0 (p+a₀))
  let orig:=fun x:ℤ=>t ((p:ℤ)+x)
  have real:Family.Window.args args v=PermissionUniversalPostprocess.dims a p j:=by
    funext i;fin_cases i <;> simp [Family.Window.args,args,v,wide,mesh,prec,exponent,dims,Term.plus,Term.minus,Term.eval,Bin.eval,
      Term.times_value,PermissionUniversalPostprocess.dims,PermissionUniversalPostprocess.wordBits,Nat.mul_comm,p]
  have pos:raw.eval v=a₀:=raw_value a p k n
  have load:view t (p+a₀) p=digits z:=(copy_value p 0 (p+a₀) m (.inl (by omega))).trans (by
    have h:=memory_view (digits z);rw [show (digits z).length=p from List.length_ofFn] at h;exact h)
  rw [view_ofFn,digits,List.ofFn_inj] at load
  have src:PermissionUniversalPostprocess.Input orig a p z:=by
    intro i;change t ((p:ℤ)+(a₀+i.val:ℕ))=_
    rw [←Nat.cast_add,←Nat.add_assoc p a₀ i.val];exact congrFun load i
  have result:=PermissionUniversalPostprocess.value a k j z orig src (PermissionUniversalPostOriginal.midpoint k j z small)
  have run:=Family.Window.run_exact PermissionUniversalPostprocess.family args prec v t orig (fun i=>by
    change t (p+i:ℕ)=t ((p:ℤ)+i);rw [Nat.cast_add])
  rw [real] at run
  let out:=rows 0 t ((Family.Window.place PermissionUniversalPostprocess.family args prec).rows v)
  have ext:view out (p+PermissionUniversalPostprocess.acc a p) (n+1)=
      view (rows 0 orig (PermissionUniversalPostprocess.family.rows (PermissionUniversalPostprocess.dims a p j)))
        (PermissionUniversalPostprocess.acc a p) (n+1):=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    rw [Nat.add_assoc];exact run.1 _
  change view (rows 0 m (file.rows v)) (p+(raw.eval v+p)) (n+1)=_
  rw [file,Family.rows,copy_template,rows_append]
  change view (rows 0 (rows 0 m (copyRows p 0 (p+raw.eval v))) _) (p+(raw.eval v+p)) (n+1)=_
  rw [pos];exact ext.trans (PermissionLucasFile.prefix_ _ _ _ _ _ fit result)

theorem ordinary:∃Q:Decider,∃o:Fin Q.k,∃f:Input→Input,∃C e:ℕ,
    PrintsWithin Q o f (fun x=>C*(x+1)^e) ∧ ∀(a p k n:ℕ) (z:Word p),k<p →
      2*z.valMinAbs.natAbs<2^p → n+1≤PermissionUniversalPostprocess.wordBits a+1 →
      Fields.bits (f (input a p k n z))=BitStream.low (n+1) (PermissionUniversalDecode.read a k p z).toNat []:=by
  obtain ⟨Q,o,f,C,e,time,read⟩:=PermissionExposedSliceFile.ordinary file (by decide) output (inc vars)
  refine ⟨Q,o,f,C,e,time,?_⟩;intro a p k n z hk small fit
  obtain ⟨j,rfl⟩:∃j,p=k+j+1:=⟨p-1-k,by omega⟩
  exact (read (dims (2^a) _ k n) (digits z)).trans (computed a k j n z small fit)

theorem size (a p k n:ℕ) (z:Word p):(input a p k n z).1=(2^a+2*p+k+n+1)*8:=by
  simp [input,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,dims,digits];ring

#print axioms computed
#print axioms ordinary
end Paper7.PermissionRightFile
