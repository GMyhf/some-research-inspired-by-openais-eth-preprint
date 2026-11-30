import Paper7.NativeHermiteThreeRecipes
import Paper7.NativeHermiteLocalValue
import Paper7.NativeHermiteLocalBounds
import Paper7.NativeHermitePackedPolynomial
import Paper7.NativeHermiteRawWords

/-! The public bit height is computed from the number of nodes, the
largest stated multiplicity, and the signed-node bit bound. The same
three register loops produce the denominator, the outer multiplier,
and the packed Taylor numerator polynomial. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Coefficients
open HermiteEmitter NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter

def args (Q H i m j b:ℕ):Fin 6→ℕ:=![Q,H,i,m,j,b]
def radiusT (q h b:Term k):Term k:=
  let r:=((Term.constant 128).times (addi q 1)).times (((addi h 1).times (addi h 1)).times (addi h 1))
  addi (((addi (b.plus h) 2).times (addi (((Term.constant 2).times r).plus h) 1))) 1
def radius:Term 6:=radiusT (.var 0) (.var 1) (.var 5)
def precision:Term 6:=(addi radius 1).times (.var 3)
def start:Term 6:=spaceT (.var 0) (.var 1)
def numP:Recipe 6:=localPacked (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) radius
def denP:Recipe 6:=denom (.var 0) (.var 1) (.var 2) (.var 3)
def outerP:Recipe 6:=outer (.var 0) (.var 1) (.var 2)
def program:Family 6:=runThree denP outerP numP start precision

theorem radius_value (Q H i m j b:ℕ):radius.eval (args Q H i m j b)=heightExponent Q H b+1:=by
  simp only [radius,radiusT,addi,Term.plus,Term.eval,Bin.eval,Term.times_value,args,Matrix.cons_val,
    heightExponent,rowSize,pow_succ,pow_zero,one_mul]
theorem precision_value (Q H i m j b:ℕ):precision.eval (args Q H i m j b)=outputWidth Q H b*m:=by
  rw [precision,Term.times_value];change (radius.eval _+1)*m=_
  rw [radius_value];rfl
theorem start_value (Q H i m j b:ℕ):start.eval (args Q H i m j b)=space Q H:=by
  simp only [start,spaceT,site,Term.plus,Term.eval,Bin.eval,Term.times_value,args,Matrix.cons_val,space]

theorem registers (Q H b:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (i:Fin Q) (j:Fin (n i.val)) (fit:∀t<Q,n t≤H):
    let m:=n i.val;let v:=args Q H i.val m j.val b;let X:=atFin Q x;let N:=atFin Q n;let Z:ℤ:=2^(heightExponent Q H b+2)
    let W:=outputWidth Q H b*m;let S:=space Q H;let out:=rows 0 (memory (words W Q H x n)) (program.rows v)
    view out (W*(2+i.val)) W=encode W (x i.val:Word W) ∧
      view out (W*S) W=encode W (HermiteInteger.denominator X N i:Word W) ∧
      view out (W*(S+1)) W=encode W ((nodalExpr X N i (.value 0)).scalar 0:Word W) ∧
      view out (W*(S+2)) W=encode W ((localExpr X N i j.val).scalar Z:Word W):=by
  let m:=n i.val;let v:=args Q H i.val m j.val b;let S:=space Q H;let W:=outputWidth Q H b*m
  let s:=image Q H x n;let ram:=memory (words W Q H x n)
  have src:Source s Q H x n:=image_source Q H x n fit
  have width_:precision.eval v=W:=precision_value ..
  have st:start.eval v=S:=start_value ..
  obtain ⟨ps,ds,os⟩:=local_safe (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) radius v s i.isLt
  obtain ⟨num_,den_⟩:=local_value (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) radius v s x n src i.isLt rfl
  have outer_:=(parts (.var 0) (.var 1) (.var 2) radius v s x n src i.isLt).2.2
  have data:=three_words denP outerP numP start precision v ram s src.zero_ src.one_
    (by rw [st];dsimp [S,space];omega) (width_.symm ▸ word_bank W Q H _ x n) (st ▸ ds) (st ▸ os) (st ▸ ps)
  rw [width_,st] at data
  have z:radius.eval v+1=heightExponent Q H b+2:=congrArg (·+1) (radius_value ..)
  change numP.value v s=(localExpr (atFin Q x) (atFin Q n) i j.val).scalar (2^(radius.eval v+1)) at num_
  rw [z] at num_
  have loc:2+i.val<S:=by change 2+i.val<2+Q+Q*H;omega
  dsimp only
  exact ⟨(data.1 _ loc).trans (congrArg (fun z:ℤ=>encode W (z:Word W)) (src.node_ i.val i.isLt)),
    den_ ▸ data.2.1,outer_ ▸ data.2.2.1,num_ ▸ data.2.2.2⟩
end Paper7.NativeHermiteMachine.Coefficients
#print axioms Paper7.NativeHermiteMachine.Coefficients.registers
