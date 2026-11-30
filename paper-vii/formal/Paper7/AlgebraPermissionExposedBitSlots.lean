import Paper7.AlgebraPermissionExposedIndexMenu
import Paper7.AlgebraPermissionExposedPower64
import Paper7.AlgebraPermissionExposedNativeHost

/-! Compute the original precision from the true number of seats and
columns, then append every explicit enabled binary bit index to the
same nonreflected host record already produced for this sample. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Paper7.PermissionExposedBitSlots
open DefinitionalCNF CNFCloning PermissionExposedGeometry PermissionExposedNativeHost PermissionExposedIndexMenu
  PermissionBareVacantProgram PermissionBarePortLookup PermissionBareLayoutContinuation PermissionExposedRawLayoutFile
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree CircuitLanguages.Preparation.ResidueSlices
open scoped Classical

def price (p P dt:ℕ) (M k:Term d):Term d:=(Term.constant (p+8*P*dt)).plus (((Term.constant 8).times M).times (k.plus (.constant 3)))
def upper (p P dt:ℕ):Term 7:=price p P dt rows_ bins
def exactT (p P dt:ℕ):Term 8:=price p P dt rows_.up (index 7)
def widthT (p P dt:ℕ):=(upper p P dt).plus (.constant 1)
def begin_:Term 7:=PermissionExposedNativeHost.start.plus PermissionExposedNativeHost.length_
def extra (p P dt:ℕ):Term 7:=(upper p P dt).times (span (widthT p P dt))
def lengthT (p P dt:ℕ):Term 7:=PermissionExposedNativeHost.length_.plus (extra p P dt)
def kept (p P dt:ℕ):Term 7:=(begin_.plus (extra p P dt)).plus (.constant 1)
def indexed (p P dt:ℕ):Family 8:=PermissionExposedIndexMenu.program (widthT p P dt).up (exactT p P dt) (upper p P dt).up begin_.up
def after_ (p P dt:ℕ):Family 7:=PermissionExposedPower64.program (indexed p P dt) bins (kept p P dt)
def program (p P dt:ℕ):Family 7:=.seq PermissionExposedNativeHost.program (after_ p P dt)

theorem price_eval (p P dt:ℕ) (M k:Term d) (v:Fin d→ℕ):
    (price p P dt M k).eval v=p+8*P*dt+8*M.eval v*(k.eval v+3):=by
  simp only [price,Term.plus,Term.eval,Bin.eval,Term.times_value]

variable {n:ℕ} (G:CNF (Fin n))
noncomputable def menu (p P dt:ℕ):List Bool:=let N:=(upper p P dt).eval (env G)
  PermissionExposedIndexMenu.table (N+1) (PermissionExposedRun.precision G p P dt) N

theorem real_price (p P dt:ℕ):
    (exactT p P dt).eval (extend (env G) (k G))=PermissionExposedRun.precision G p P dt ∧
    PermissionExposedRun.precision G p P dt≤(upper p P dt).eval (env G):=by
  have actual:=PermissionExposedNativeHostWidth.exact_rows G
  have q:bins.eval (env G)=64^(k G):=(PermissionBareVacantProgram.fields G).2.1
  have pow:64^(k G)=2^(6*k G):=by rw [pow_mul];rfl
  have small:k G≤bins.eval (env G):=by have:=Nat.lt_two_pow_self (n:=6*k G);omega
  constructor
  · rw [exactT,price_eval,Term.lifted,PermissionExposedReplySlice.index_eval,actual];rfl
  · rw [upper,price_eval,actual];apply Nat.add_le_add_left;apply Nat.mul_le_mul_left;omega

theorem computed (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3) (p P dt:ℕ):
    let v:=env G;let a:=PermissionExposedNativeHost.start.eval v
    view (rows 0 (PermissionBareLayoutFile.bank G) ((program p P dt).rows v)) a ((lengthT p P dt).eval v)=
      PermissionExposedNativeHost.record G small three++menu G p P dt:=by
  let v:=env G;let z:=extend v (k G);let old:=PermissionBareLayoutFile.bank G
  let H:=PermissionExposedNativeHost.program;let m:=rows 0 old (H.rows v)
  let a:=PermissionExposedNativeHost.start.eval v;let w:=PermissionExposedNativeHost.length_.eval v
  let b:=a+w;let N:=(upper p P dt).eval v;let W:=N+1;let t:=PermissionExposedRun.precision G p P dt
  let cap:=b+N*(1+W);let ans:=menu G p P dt;let mid:=rows 0 m ((indexed p P dt).rows z)
  let last:=rows 0 m ((after_ p P dt).rows v)
  have first_:view m a w=PermissionExposedNativeHost.record G small three:=PermissionExposedNativeHost.computed G small three
  have num:bins.eval v=64^(k G):=(PermissionBareVacantProgram.fields G).2.1
  have u:(upper p P dt).up.eval z=N:=Term.lifted ..
  have d:begin_.up.eval z=b:=Term.lifted ..
  have ww:(widthT p P dt).up.eval z=W:=Term.lifted ..
  have extra_: (extra p P dt).eval v=N*(1+W):=Term.times_value ..
  have dest:(room (widthT p P dt).up (upper p P dt).up begin_.up).eval z=cap:=by
    change begin_.up.eval z+((upper p P dt).up.times (span (widthT p P dt).up)).eval z=_
    rw [d,Term.times_value,u];change b+N*(1+(widthT p P dt).up.eval z)=_;rw [ww]
  have size:ans.length=N*(1+W):=length_ W t N
  have top:(kept p P dt).eval v=cap+1:=by change b+(extra p P dt).eval v+1=_;rw [extra_]
  have kept_:=PermissionExposedPower64.recovered (indexed p P dt) bins (kept p P dt) v m (k G) num
  have agree_:agree (cap+1) last mid:=top ▸ kept_
  have tape:=PermissionExposedIndexMenu.written (widthT p P dt).up (exactT p P dt) (upper p P dt).up begin_.up z m
    (by rw [u,ww];exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ N)))
  rw [ww,(real_price G p P dt).1,u,d,dest] at tape
  have active:PermissionExposedWriting.Writes cap b ans m mid:=tape
  have head:view last a w=view m a w:=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    have lt:a+i.val<b:=Nat.add_lt_add_left i.isLt a
    have ct:b≤cap:=Nat.le_add_right ..
    exact (agree_ _ (by omega)).trans (active.2 _ (by omega) (.inl lt))
  have body:view last b ans.length=ans:=by
    apply Eq.trans _ active.1;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    have ix:i.val<N*(1+W):=i.isLt.trans_eq size
    exact agree_ _ ((Nat.add_lt_add_left ix b).trans_le (Nat.le_succ cap))
  dsimp only;rw [program,Family.rows,rows_append]
  change view last a (w+(extra p P dt).eval v)=_;rw [extra_,←size,view_append,head,first_];exact congrArg (_++·) body

#print axioms real_price
#print axioms computed
end Paper7.PermissionExposedBitSlots
