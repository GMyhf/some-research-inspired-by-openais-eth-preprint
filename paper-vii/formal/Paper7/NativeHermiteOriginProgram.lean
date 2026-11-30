import Paper7.NativeHermiteCoefficientRegisters
import Paper7.NativeHermitePairWriter

/-! A single Boolean family from the literal node and multiplicity file
to both signed words of the unfolded integer origin coefficient. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Coefficients
open HermiteEmitter NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def reg (i:Term 6):Term 6:=precision.times i
def nodeAt:Term 6:=reg (site (.var 2))
def denAt:Term 6:=reg start
def scalarAt:Term 6:=reg (addi start 1)
def packedAt:Term 6:=reg (addi start 2)
def work:Term 6:=reg (addi start 3)
def accAt:Term 6:=afterDigits radius precision (.var 3) work
def lastWork:Term 6:=accAt.plus precision
def post:Family 6:=packedHorner radius precision (.var 3) packedAt nodeAt work
def finish:Family 6:=pairWriter precision scalarAt accAt denAt lastWork
def answer:Term 6:=multiplyOut precision lastWork
def width:Term 6:=precision.plus precision
@[irreducible] def machine:Family 6:=.seq program (.seq post finish)

theorem output (Q H b:ℕ) (x:ℕ→ℤ) (n:ℕ→ℕ) (i:Fin Q) (j:Fin (n i.val)) (fit:∀t<Q,n t≤H)
    (height:∀t<Q,|x t|≤(2:ℤ)^b):
    let m:=n i.val;let v:=args Q H i.val m j.val b;let xs:=atFin Q x;let ns:=atFin Q n
    let W:=outputWidth Q H b*m;let u:=rows 0 (memory (words W Q H x n)) (machine.rows v);let p:=emit xs ns i j.val
    view u (answer.eval v) (width.eval v)=encode W (p.1:Word W)++encode W (p.2:Word W):=by
  let m:=n i.val;let v:=args Q H i.val m j.val b;let xs:=atFin Q x;let ns:=atFin Q n;let P:=localExpr xs ns i j.val
  let W:=outputWidth Q H b*m;let S:=space Q H;let ram:=memory (words W Q H x n);let mid:=rows 0 ram (program.rows v)
  let old:=rows 0 mid (post.rows v);let A:=(nodalExpr xs ns i (.value 0)).scalar 0
  let h:=horner (Expr.get (P.dense m)) (-x i.val) m 0
  have wp:precision.eval v=W:=precision_value .. 
  have radix_:radius.eval v=heightExponent Q H b+1:=radius_value ..
  have sw:(radius.eval v+1)*m=W:=by rw [radix_];rfl
  have node_:nodeAt.eval v=W*(2+i.val):=by rw [nodeAt,reg,Term.times_value,wp];rfl
  have slot_ (j:ℕ):(reg (addi start j)).eval v=W*(S+j):=by
    rw [reg,Term.times_value,wp];change W*(start.eval v+j)=_;rw [show start.eval v=S from start_value ..]
  have slot0:denAt.eval v=W*S:=by rw [denAt,reg,Term.times_value,wp,show start.eval v=S from start_value ..]
  obtain ⟨nd,denV,outerV,pack⟩:=registers Q H b x n i j fit
  have dest:work.eval v=W*(S+3):=slot_ 3
  have cfit:nodeAt.eval v+W≤work.eval v:=by
    rw [node_,dest];apply before;change 2+i.val<2+Q+Q*H+3;omega
  have pfit:packedAt.eval v+W≤work.eval v:=by rw [show packedAt.eval v=W*(S+2) from slot_ 2,dest];exact before _ _ _ (by omega)
  have cc:∀r<m,(P.poly.coeff r).natAbs<2^radius.eval v:=by
    intro r hr;rw [radix_]
    exact coefficient_small xs ns i j H b (fun t=>fit t.val t.isLt) (fun t=>height t.val t.isLt) r hr
  have xv:view mid (nodeAt.eval v) (precision.eval v)=encode _ (x i.val:Word (precision.eval v)):=by rw [wp,node_];exact nd
  have pv:view mid (packedAt.eval v) ((radius.eval v+1)*m)=encode _ (P.scalar ((2:ℤ)^(radius.eval v+1)):Word ((radius.eval v+1)*m)):=by
    rw [sw,radix_,show packedAt.eval v=W*(S+2) from slot_ 2];exact pack
  have hor:=horner_value P radius precision (.var 3) packedAt nodeAt work v mid (x i.val) cc (sw ▸ pfit) (wp ▸ cfit) xv pv
  have hpos:work.eval v≤accAt.eval v:=by change work.eval v≤work.eval v+_+_+4+_;omega
  have dn:denAt.eval v+W≤work.eval v:=by rw [slot0,dest];exact before _ _ _ (by omega)
  have on_:scalarAt.eval v+W≤work.eval v:=by rw [show scalarAt.eval v=W*(S+1) from slot_ 1,dest];exact before _ _ _ (by omega)
  have dg:view old (denAt.eval v) W=encode _ (HermiteInteger.denominator xs ns i:Word W):=
    (below_view mid old (work.eval v) _ _ hor.1 dn).trans (slot0 ▸ denV)
  have og:view old (scalarAt.eval v) W=encode _ (A:Word W):=
    (below_view mid old (work.eval v) _ _ hor.1 on_).trans ((slot_ 1) ▸ outerV)
  have upper:work.eval v≤lastWork.eval v:=hpos.trans (Nat.le_add_right ..)
  have end_:=pair_written precision scalarAt accAt denAt lastWork v old A h (HermiteInteger.denominator xs ns i)
    (wp ▸ on_.trans upper) le_rfl (wp ▸ dn.trans upper) (wp ▸ og) hor.2 (wp ▸ dg)
  rw [wp] at end_
  dsimp only
  rw [machine,Family.rows,Family.rows,rows_append,rows_append]
  change view (rows 0 old (finish.rows v)) (answer.eval v) (precision.eval v+precision.eval v)=_
  rw [wp];apply end_.trans;congr 1
  change encode W (HermiteInteger.denominator xs ns i:Word W)=encode W ((emit xs ns i j.val).2:Word W)
  rw [emit_pair]

end Paper7.NativeHermiteMachine.Coefficients
#print axioms Paper7.NativeHermiteMachine.Coefficients.output
