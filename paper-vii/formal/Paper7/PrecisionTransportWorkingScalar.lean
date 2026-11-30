import Paper7.PrecisionTransportPublicFrame
import Paper7.NativeDfsOriginMultiplier
import Paper7.NativeDfsOriginWord
import Paper7.AlgebraPermissionExposedSliceFile

/-! A fixed ordinary machine takes the two actual signed coefficient
words, the computed maximum pole, and the return width. Its public
ratio program safely overclears both integer operands, then reads the
exact upper slice that gives the minimally required source scalar. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.ScaleFile
open NativeDfsOrigin NativeRationalLocalProgram NativeBinary FinitePrecision TruncatedProbeMenu NativeCauchy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
def params (W A p:ℕ):Fin 3→ℕ:=![W,A,p]
abbrev width:Term 3:=.var 0
abbrev pole_:Term 3:=.var 1
def target:Term 3:=pole_.plus ((Term.var 2).plus (.constant 1))
def reserve:Term 3:=width.plus pole_
def full:Term 3:=width.plus target
def at_:Term 3:=width.plus width
def family:Family 3:=Signed.ratio reserve full (.constant 0) (width.minus (.constant 1)) width (width.minus (.constant 1)) at_
def slot:Term 3:=(Signed.valueAt full at_).plus width
def file (W A p:ℕ) (x y:ℤ):Input:=RawFamily.binarySource (by decide:3≤252) (params W A p)
  (encode W (x:Word W)++encode W (y:Word W))
theorem signed_height {W:ℕ} {x y:ℤ} (h:2*x.natAbs<2^W ∧ 2*y.natAbs<2^W) (ny:y≠0):
    0<W ∧ x.natAbs<2^(W-1) ∧ y.natAbs<2^(W-1):=by
  cases W with
  | zero=>have n:=Int.natAbs_pos.mpr ny;rw [pow_zero] at h;omega
  | succ k=>
    rw [pow_succ'] at h
    exact ⟨Nat.succ_pos _,Nat.lt_of_mul_lt_mul_left h.1,Nat.lt_of_mul_lt_mul_left h.2⟩
theorem emitted_pair (W A p:ℕ) (x y:ℤ) (scalar:Base) (nzero:y≠0)
    (hs:2*x.natAbs<2^W ∧ 2*y.natAbs<2^W)
    (hr:rationalMap scalar=2^A*((x:ℚ)/(y:ℚ))):
    let v:=params W A p;let m:=memory (encode W (x:Word W)++encode W (y:Word W))
    view (rows 0 m (family.rows v)) (slot.eval v) (target.eval v)=encode (A+(p+1)) (TruncatedProbeMenu.reduce (A+(p+1)) scalar):=by
  intro v m
  let B:=W+A;let T:=A+(p+1);let P:=W+T
  have Wv:width.eval v=W:=rfl
  have av:A≤B:=Nat.le_add_left _ _
  obtain ⟨pos,xfit,yfit⟩:=signed_height hs nzero
  have dfit:y.natAbs≤2^B:=yfit.le.trans (Nat.pow_le_pow_right (by decide) ((Nat.sub_le W 1).trans (Nat.le_add_right _ _)))
  have len:W-1+1=W:=Nat.sub_add_cancel pos
  have raw:=view_split m 0 (encode W (x:Word W)) (encode W (y:Word W)) (memory_view _)
  simp only [encode_length,Nat.zero_add] at raw
  have srcx:view m 0 (W-1+1)=encode (W-1+1) (x:Word (W-1+1)):=by rw [len];exact raw.1
  have srcy:view m W (W-1+1)=encode (W-1+1) (y:Word (W-1+1)):=by rw [len];exact raw.2
  let end_:=(Signed.valueAt full at_).eval v;let out:=rows 0 m (family.rows v)
  have machine:=Signed.ratio_value reserve full (.constant 0) (width.minus (.constant 1)) width (width.minus (.constant 1)) at_ v m x y nzero dfit
    (show B<P by dsimp [B,P,T];omega) xfit yfit (by change 0+(W-1+1)≤W+W;omega) (by change W+(W-1+1)≤W+W;omega) srcx srcy
  have eq_:localized B (oriented x y) y.natAbs=(2:Base)^W*scalar:=by
    have q:=factor A B x y nzero dfit av (scalar) hr
    rw [show B-A=W from Nat.add_sub_cancel W A] at q;exact q
  have source:view out end_ (W+T)=encode (W+T) (TruncatedProbeMenu.reduce (W+T) ((2:Base)^W*scalar)):=by
    change view out end_ P=_
    have got:view out end_ P=encode P (value P B (oriented x y) y.natAbs):=machine.2
    rw [got,local_reduction P B _ _ (Int.natAbs_pos.mpr nzero) dfit,eq_]
  have slice:=WordRows.upper_slice out end_ T W _ source
  rw [(PromisePrecision.scaled_word T W (scalar)).2] at slice
  exact slice
theorem emitted {a u M:ℕ} (i:Index a u M) (p:ℕ):
    let W:=bitWidth i;let A:=budget a u M;let x:=left (M:=M) i.1 i.2.val;let y:=right (M:=M) i.1 i.2.val
    let v:=params W A p;let m:=memory (encode W (x:Word W)++encode W (y:Word W))
    view (rows 0 m (family.rows v)) (slot.eval v) (target.eval v)=encode (A+(p+1)) (TruncatedProbeMenu.reduce (A+(p+1)) (scaled i)):=by
  apply emitted_pair _ _ _ _ _ _ (nonzero _ _) (heights i.1 i.2)
  rw [scaled_spec,ratio]
theorem pair_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀W A p:ℕ,∀x y:ℤ,∀value_:Base,y≠0→(2*x.natAbs<2^W ∧ 2*y.natAbs<2^W)→
      rationalMap value_=2^A*((x:ℚ)/(y:ℚ))→
      Fields.bits (f (file W A p x y))=encode (A+(p+1)) (TruncatedProbeMenu.reduce (A+(p+1)) value_):=by
  obtain ⟨D,o,f,C,e,clk,write⟩:=PermissionExposedSliceFile.ordinary family (by decide:3≤252) slot target
  exact ⟨D,o,f,C,e,clk,fun W A p x y c nz fits eq_ => (write ..).trans (emitted_pair W A p x y c nz fits eq_)⟩
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀{a u M:ℕ} (i:Index a u M) (p:ℕ),
      let W:=bitWidth i;let A:=budget a u M
      Fields.bits (f (file W A p (left (M:=M) i.1 i.2.val) (right (M:=M) i.1 i.2.val)))=
        encode (A+(p+1)) (TruncatedProbeMenu.reduce (A+(p+1)) (scaled i)):=by
  obtain ⟨D,o,f,C,e,clk,write⟩:=PermissionExposedSliceFile.ordinary family (by decide:3≤252) slot target
  refine ⟨D,o,f,C,e,clk,?_⟩;intro a u M i p W A
  exact (write ..).trans (emitted i p)
end Paper7.NativeRow.PublicFile.ScaleFile
#print axioms Paper7.NativeRow.PublicFile.ScaleFile.ordinary
