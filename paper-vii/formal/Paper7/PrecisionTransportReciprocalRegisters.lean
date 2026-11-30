import Paper7.PrecisionTransportReciprocal
import Paper7.NativeHermiteOriginProgram

/-! The original centered grid supplies the local denominator and the
actual packed geometric series. Balanced-radix decoding selects its
requested low Taylor coefficient before any substitution at the origin. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Reciprocal
open NativeHermiteMachine NativeHermiteMachine.Coefficients HermiteEmitter NativeBinary FinitePrecision
  Polynomial WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped BigOperators Classical
abbrev qT:Term 6:=.var 0
abbrev hT:Term 6:=.var 1
abbrev iT:Term 6:=.var 2
abbrev mT:Term 6:=.var 3
abbrev rT:Term 6:=.var 4
def denominator:Recipe 6:=(D qT hT iT).pow_ mT
def packed:Recipe 6:=localPacked qT hT iT mT (.constant 0) radius
def rowsOf:Family 6:=runThree denominator zeroR packed start precision
def readOut:Family 6:=.seq rowsOf (NativeSignedRadix.decodeProgram radius precision mT packedAt work)
def place:Term 6:=(NativeSignedRadix.resultAt radius mT work).plus (precision.times rT)
theorem register_values (Q H b:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (i:Fin Q) (r:Fin (n i.val)) (fit:∀t<Q,n t≤H):
    let m:=n i.val;let v:=args Q H i.val m r.val b;let xs:=atFin Q x;let ns:=atFin Q n
    let W:=outputWidth Q H b*m;let S:=space Q H;let P:=localExpr xs ns i 0
    let out:=rows 0 (memory (words W Q H x n)) (rowsOf.rows v)
    view out (W*S) W=encode W (((HermiteInteger.den xs ns i)^m:ℤ):Word W) ∧
    view out (W*(S+2)) W=encode W (P.scalar ((2:ℤ)^(heightExponent Q H b+2)):Word W):=by
  intro m v xs ns W S P out
  let s:=image Q H x n;let ram:=memory (words W Q H x n)
  have src:=image_source Q H x n fit
  have w:precision.eval v=W:=precision_value ..;have bnd:start.eval v=S:=start_value ..
  have two:2≤S:=by dsimp [S,space];omega
  have low:(atNode iT).Legal v S:=by change 2+i.val<2+Q+Q*H;omega
  have Dlegal:(D qT hT iT).Legal v S:=nodal_safe qT hT iT _ v s S le_rfl low
  have Dval:(D qT hT iT).value v s=HermiteInteger.den xs ns i:=by
    have h_:= (parts qT hT iT radius v s x n src i.isLt).1
    rw [Expr.scalar_spec,den_poly,eval_C] at h_;exact h_
  have den_:denominator.value v s=(HermiteInteger.den xs ns i)^m:=by
    rw [denominator,((D qT hT iT).powered mT v s S).1,Dval];rfl
  have packed_:packed.value v s=P.scalar ((2:ℤ)^(heightExponent Q H b+2)):=by
    have h_:= (local_value qT hT iT mT (.constant 0) radius v s x n src i.isLt rfl).1
    have rad:radius.eval v+1=heightExponent Q H b+2:=congrArg (·+1) (radius_value ..)
    change packed.value v s=P.scalar ((2:ℤ)^(radius.eval v+1)) at h_
    rw [rad] at h_;exact h_
  have dc:denominator.Legal v S:=((D qT hT iT).powered mT v s S).2 Dlegal
  have pc:packed.Legal v S:=(local_safe qT hT iT mT (.constant 0) radius v s i.isLt).1
  have zero:zeroR.Legal v S:=by change 0<S;omega
  have result_:=three_words denominator zeroR packed start precision v ram s src.zero_ src.one_ (bnd ▸ two)
    (w.symm ▸ word_bank W Q H _ x n) (bnd ▸ dc) (bnd ▸ zero) (bnd ▸ pc)
  rw [w,bnd,den_,packed_] at result_
  exact ⟨result_.2.1,result_.2.2.2⟩
theorem words_at (Q H b:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (i:Fin Q) (r:Fin (n i.val))
    (fit:∀t<Q,n t≤H) (height:∀t<Q,|x t|≤(2:ℤ)^b):
    let m:=n i.val;let v:=args Q H i.val m r.val b;let xs:=atFin Q x;let ns:=atFin Q n
    let W:=outputWidth Q H b*m;let ram:=memory (words W Q H x n);let P:=localExpr xs ns i 0
    view (rows 0 ram (readOut.rows v)) (place.eval v) (precision.eval v)=encode W (P.poly.coeff r.val:Word W) ∧
      view (rows 0 ram (rowsOf.rows v)) (denAt.eval v) (precision.eval v)=encode W (((HermiteInteger.den xs ns i)^m:ℤ):Word W):=by
  intro m v xs ns W ram P
  let S:=space Q H;let mid:=rows 0 ram (rowsOf.rows v)
  have w:precision.eval v=W:=precision_value ..;have st:start.eval v=S:=start_value ..
  have rad:radius.eval v=heightExponent Q H b+1:=radius_value ..
  have width_:(radius.eval v+1)*m=W:=by rw [rad];rfl
  have slots (k:ℕ):(reg (addi start k)).eval v=W*(S+k):=by rw [reg,Term.times_value,w];change W*(start.eval v+k)=_;rw [st]
  have fit_:packedAt.eval v+(radius.eval v+1)*m≤work.eval v:=by
    rw [width_,show packedAt.eval v=W*(S+2) from slots 2,show work.eval v=W*(S+3) from slots 3];exact before _ _ _ (by omega)
  obtain ⟨den_,pack_⟩:=register_values Q H b x n i r fit
  have small (j:ℕ) (hj:j<m):(P.poly.coeff j).natAbs<2^radius.eval v:=by
    rw [rad];exact coefficient_small xs ns i ⟨0,(Nat.zero_le _).trans_lt r.isLt⟩ H b
      (fun z=>fit z.val z.isLt) (fun z=>height z.val z.isLt) j hj
  have packed_:view mid (packedAt.eval v) ((radius.eval v+1)*m)=encode _ (P.scalar ((2:ℤ)^(radius.eval v+1)):Word ((radius.eval v+1)*m)):=by
    rw [width_,rad,show packedAt.eval v=W*(S+2) from slots 2];exact pack_
  have slot:= (unpacked P radius precision mT packedAt work v mid fit_ small packed_).2 r.val r.isLt
  have answer:place.eval v=(NativeSignedRadix.resultAt radius mT work).eval v+precision.eval v*r.val:=by
    simp only [place,Term.plus,Term.eval,Bin.eval,Term.times_value];rfl
  constructor
  · rw [readOut,Family.rows,rows_append,answer];rw [w] at slot;rw [w];exact slot
  · rw [denAt,reg,Term.times_value,w,st];exact den_
end Paper7.NativeRow.PublicFile.Reciprocal
#print axioms Paper7.NativeRow.PublicFile.Reciprocal.words_at
