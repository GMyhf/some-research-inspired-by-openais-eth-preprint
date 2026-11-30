import Paper7.NativeMersenneRegisters

/-! Verified physical additions, subtractions, multiplications, and
copies for the fixed bank of ring registers. An operand can also be
the original constant one in the source prefix. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary PermissionJetRingRegisters PermissionJetProductCell Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

abbrev Ref:=Option Reg
def src (S:Slots k):Ref→Term k
  | none=>.constant 0
  | some i=>S.addr i

def read {A:Type*} [One A] (regs:Reg→Option A):Ref→Option A
  | none=>some 1
  | some i=>regs i

theorem input (S:Slots k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (deg:f.natDegree=n+1) (ed:S.e.eval v=n+1) (fit:Geometry (S.w.eval v) (S.ell.eval v) (n+1) (S.base.eval v) (S.table.eval v))
    {m:ℤ→Bool} {regs:Reg→Option (AlgebraWord f (S.w.eval v) (S.ell.eval v))}
    (old:View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v) m regs)
    (r:Ref) (x:AlgebraWord f (S.w.eval v) (S.ell.eval v)) (hx:read regs r=some x):
    (src S r).eval v+NativeJetStore.size (S.w.eval v) (S.ell.eval v) (n+1)≤S.cap.eval v+1 ∧ rep f hm deg m ((src S r).eval v) x:=by
  rw [cap_value,ed]
  cases r with
  | none=>
    have eq_:1=x:=Option.some.inj hx
    refine ⟨?_,eq_ ▸ old.one⟩
    change 0+_≤_;have h:=fit.one;omega
  | some i=>
    change (S.addr i).eval v+_≤_ ∧ rep _ _ _ _ ((S.addr i).eval v) _
    rw [addr_value,ed];exact ⟨in_bank ..,old.reg i x hx⟩

inductive Arithmetic where | add | sub | mul
def value {A:Type*} [CommRing A]:Arithmetic→A→A→A
  | .add,x,y=>x+y
  | .sub,x,y=>x-y
  | .mul,x,y=>x*y

def arithmetic (S:Slots k) (op:Arithmetic) (a b:Ref) (d:Reg):Family k:=
  match op with
  | .add=>NativeJetStore.linearT true S.w S.ell S.e (src S a) (src S b) (S.addr d) S.cap
  | .sub=>NativeJetStore.linearT false S.w S.ell S.e (src S a) (src S b) (S.addr d) S.cap
  | .mul=>NativeJetStore.productT S.w S.ell S.e (src S a) (src S b) S.table (S.addr d) S.cap

theorem calculated (S:Slots k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    {n:ℕ} (deg:f.natDegree=n+1) (ed:S.e.eval v=n+1) (fit:Geometry (S.w.eval v) (S.ell.eval v) (n+1) (S.base.eval v) (S.table.eval v))
    {m:ℤ→Bool} {regs:Reg→Option (AlgebraWord f (S.w.eval v) (S.ell.eval v))}
    (old:View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v) m regs)
    (op:Arithmetic) (a b:Ref) (d:Reg) (x y:AlgebraWord f (S.w.eval v) (S.ell.eval v))
    (hx:read regs a=some x) (hy:read regs b=some y):
    View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v)
      (rows 0 m ((arithmetic S op a b d).rows v)) (Function.update regs d (some (value op x y))):=by
  obtain ⟨af,ax⟩:=input S v f hm deg ed fit old a x hx
  obtain ⟨bf,by_⟩:=input S v f hm deg ed fit old b y hy
  let sz:=NativeJetStore.size (S.w.eval v) (S.ell.eval v) (n+1)
  have dst:(S.addr d).eval v+sz≤S.cap.eval v+1:=by rw [addr_value,cap_value,ed];exact in_bank ..
  have safe:(S.table.eval v)+(S.w.eval v)*((n+1)*(n+1)*(n+1))≤S.cap.eval v+1:=by
    have h:=fit.table;rw [cap_value,ed];omega
  have cc:S.cap.eval v=S.base.eval v+5*sz:=by rw [cap_value,ed]
  have da:(S.addr d).eval v=S.base.eval v+d.val*sz:=by rw [addr_value,ed]
  cases op with
  | add=>
    rw [arithmetic,NativeJetStore.linear_rows,ed];have result:=NativeJetStore.linear_value f hm deg true m _ _ _ _ x y af bf dst ax by_
    rw [cc,da] at result ⊢
    exact changed f hm deg d _ fit old result.1 result.2
  | sub=>
    rw [arithmetic,NativeJetStore.linear_rows,ed];have result:=NativeJetStore.linear_value f hm deg false m _ _ _ _ x y af bf dst ax by_
    rw [cc,da] at result ⊢
    exact changed f hm deg d _ fit old result.1 result.2
  | mul=>
    rw [arithmetic,NativeJetStore.product_rows,ed];have result:=NativeJetStore.product_value f hm deg m _ _ _ _ _ x y ⟨af,bf,safe⟩ dst ax by_ old.table
    rw [cc,da] at result ⊢
    exact changed f hm deg d _ fit old result.1 result.2

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.calculated
