import Paper7.PrecisionTransportPublicCoefficients
import Paper7.NativeHermiteMeshFile

/-! A single ordinary file machine reads the original mesh parameters
and emits both signed coordinates for the quotient-jet multiplier.
The two integers are distinct from the Hermite inverse-jet weight. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile
open NativeHermiteMachine NativeHermiteMachine.Mesh NativeHermiteMachine.Coefficients
  NativeMesh NativeDfsSchedule.Point.Menu FinitePrecision NativeBinary HermiteEmitter
  WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
abbrev ix:Term 6:=.var 2
abbrev jj:Term 6:=.var 4
def address:Recipe 6:=.read (site ix)
def upper:Recipe 6:=timesR (nodal (.var 0) (.var 1) ix zeroR) ((minusR zeroR address).pow_ jj)
def lower:Recipe 6:=timesR (nodal (.var 0) (.var 1) ix address)
  ((plusR oneR oneR).pow_ ((addi (.var 5) 1).times jj))
def rowsRun:Family 6:=runThree upper lower zeroR start precision
theorem registers (Q H a:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (i:Fin Q) (j:Fin (n i.val)) (bounded:∀t<Q,n t≤H):
    let ns:=args Q H i.val (n i.val) j.val a;let W:=outputWidth Q H a*n i.val;let S:=space Q H
    let out:=Interpreter.rows 0 (memory (words W Q H x n)) (rowsRun.rows ns)
    view out (W*S) W=encode W ((product Q i.val x n 0*(-x i.val)^j.val:ℤ):Word W) ∧
    view out (W*(S+1)) W=encode W ((product Q i.val x n (x i.val)*2^((a+1)*j.val):ℤ):Word W):=by
  let v:=args Q H i.val (n i.val) j.val a;let W:=outputWidth Q H a*n i.val;let S:=space Q H
  let s:=image Q H x n;let ram:=memory (words W Q H x n)
  have src:Source s Q H x n:=image_source Q H x n bounded
  have st:start.eval v=S:=start_value ..;have w:precision.eval v=W:=precision_value ..
  have bound:2+i.val<S:=by change 2+i.val<2+Q+Q*H;omega
  have two:2≤S:=by unfold S space;omega
  have zero:zeroR.Legal v S:=by change 0<S;omega
  have one:oneR.Legal v S:=by change 1<S;omega
  have ad:address.Legal v S:=bound
  have u:upper.Legal v S:=⟨nodal_safe (.var 0) (.var 1) ix zeroR v s S le_rfl zero,((minusR zeroR address).powered jj v s S).2 ⟨zero,ad⟩⟩
  have d:lower.Legal v S:=⟨nodal_safe (.var 0) (.var 1) ix address v s S le_rfl ad,((plusR oneR oneR).powered _ v s S).2 ⟨one,one⟩⟩
  have got:=three_words upper lower zeroR start precision v ram s src.zero_ src.one_ (st ▸ two) (w.symm ▸ word_bank W Q H _ x n) (st ▸ u) (st ▸ d) (st ▸ zero)
  have cell:address.value v s=x i.val:=src.node_ i.val i.isLt
  have upval:upper.value v s=product Q i.val x n 0*(-x i.val)^j.val:=by
    rw [upper,times_value,nodal_value (.var 0) (.var 1) ix zeroR v s x n src,((minusR zeroR address).powered jj v s S).1,minus_value]
    change product Q i.val x n (s 0)*(s 0-address.value v s)^j.val=_;rw [src.zero_,cell,zero_sub]
  have loval:lower.value v s=product Q i.val x n (x i.val)*2^((a+1)*j.val):=by
    rw [lower,times_value,nodal_value (.var 0) (.var 1) ix address v s x n src,((plusR oneR oneR).powered _ v s S).1,plus_value,Term.times_value]
    change product Q i.val x n (address.value v s)*(s 1+s 1)^((a+1)*j.val)=_;rw [src.one_,cell];norm_num
  rw [w,st,upval,loval] at got
  exact ⟨got.2.1,got.2.2.1⟩
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun q=>A*(q+1)^e) ∧
    ∀{a u M:ℕ}(t:Points a u) (j:Fin (count (h M u) t)),
      let m:=count (h M u) t;let W:=outputWidth (2^(a+1)) (h M u*u) a*m
      Fields.bits (f (RawFamily.binarySource (by decide:7≤252) (dimensions a u (h M u) t.val.val j.val m) []))=
        encode W (left (M:=M) t j.val:Word W)++encode W (right (M:=M) t j.val:Word W):=by
  obtain ⟨D,o,f,A,e,clock,mesh⟩:=source_file
  obtain ⟨E,i,g,B,d,emit,raw⟩:=PermissionExposedSliceFile.ordinary rowsRun (by decide:6≤252) (precision.times start) (precision.plus precision)
  obtain ⟨C,z,whole⟩:=NativeGraphProgram.composed clock emit
  refine ⟨_,_,_,C,z,whole,?_⟩;intro a u M t j m W
  let Q:=2^(a+1);let H:=h M u*u;let ns:=orderAt a u (h M u);let i:=number t
  have same:ns i.val=m:=chosen_order _ t
  let index:Fin (ns i.val):=⟨j.val,by rw [same];exact j.isLt⟩
  let v:=args Q H i.val (ns i.val) j.val a;let words_:=words W Q H (coord a) ns;let s:=space Q H
  have ww:precision.eval v=W:=(precision_value ..).trans (congrArg (outputWidth Q H a*·) same)
  have fields:=registers Q H a (coord a) ns i index (fun j _=>bounded_order a u (h M u) j)
  change Fields.bits (g (f _))=_;rw [mesh a u (h M u) t j.val (Nat.zero_lt_of_lt j.isLt)]
  have out:=raw v words_;rw [Term.times_value,ww,start_value,show (precision.plus precision).eval v=W+W from congrArg₂ (·+·) ww ww,view_append] at out
  rw [←Nat.mul_succ] at out
  obtain ⟨n,d⟩:=scanned (M:=M) t j.val
  dsimp only [index] at fields;rw [same] at fields
  rw [←n] at fields;rw [←d] at fields
  have sameArgs:args Q H i.val m j.val a=v:=by unfold v;rw [same]
  rw [sameArgs] at fields
  have spelled:Coefficients.source Q H a (coord a) ns i.val j.val=RawFamily.binarySource (by decide:6≤252) v words_:=by
    change RawFamily.binarySource _ v (words (outputWidth Q H a*ns i.val) Q H (coord a) ns)=RawFamily.binarySource _ v (words W Q H (coord a) ns)
    rw [show outputWidth Q H a*ns i.val=W from congrArg (outputWidth Q H a*·) same]
  change Fields.bits (g (Coefficients.source Q H a (coord a) ns i.val j.val))=_
  rw [spelled];exact out.trans (congrArg₂ (·++·) fields.1 fields.2)
end Paper7.NativeRow.PublicFile
#print axioms Paper7.NativeRow.PublicFile.ordinary
