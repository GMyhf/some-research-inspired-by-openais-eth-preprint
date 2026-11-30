import Paper7.NativeJetStoreFrame
import Paper7.NativeJetBinaryPrint
import Paper7.NativeCauchyMode
import Paper7.NativeJetRangeFrame

/-! The scalar-aggregation machine retains one original jet and its
actual multiplication table before a fixed bank of working registers.
Every addressed arithmetic operation has an explicit finite register
window and preserves the other registers and source data. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary PermissionJetRingRegisters PermissionJetProductCell Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

abbrev Reg:=Fin 5
structure Slots (k:ℕ) where
  w:Term k
  ell:Term k
  e:Term k
  L:Term k
  center:Term k
  t:Term k
  table:Term k
  base:Term k

def Slots.size (S:Slots k):Term k:=NativeJetStore.sizeT S.w S.ell S.e
def Slots.addr (S:Slots k) (i:Reg):Term k:=S.base.plus ((Term.constant i.val).times S.size)
def Slots.cap (S:Slots k):Term k:=S.base.plus ((Term.constant 5).times S.size)
def Slots.above (S:Slots k):Term k:=(S.cap.plus ((Term.constant 2).times S.size)).plus (.constant 1)
def Slots.up (S:Slots k):Slots (k+1):=⟨S.w.up,S.ell.up,S.e.up,S.L.up,S.center.up,S.t.up,S.table.up,S.base.up⟩

structure View (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell base tab:ℕ) (mem:ℤ→Bool) (regs:Reg→Option (AlgebraWord f w ell)):Prop where
  one:rep f hm deg mem 0 (1:AlgebraWord f w ell)
  table:tableHolds mem (n+1) tab (PermissionJetRingRegisters.table (n:=n) f w)
  reg:∀i x,regs i=some x → rep f hm deg mem (base+i.val*NativeJetStore.size w ell (n+1)) x

structure Geometry (w ell e base tab:ℕ):Prop where
  one:NativeJetStore.size w ell e≤base
  table:tab+w*(e*e*e)≤base

theorem addr_value (S:Slots k) (i:Reg) (v:Fin k→ℕ):
    (S.addr i).eval v=S.base.eval v+i.val*NativeJetStore.size (S.w.eval v) (S.ell.eval v) (S.e.eval v):=by simp only [Slots.addr,Slots.size,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeJetStore.size]
theorem cap_value (S:Slots k) (v:Fin k→ℕ):
    S.cap.eval v=S.base.eval v+5*NativeJetStore.size (S.w.eval v) (S.ell.eval v) (S.e.eval v):=by simp only [Slots.cap,Slots.size,NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeJetStore.size]

theorem in_bank (base S:ℕ) (i:Reg):base+i.val*S+S≤base+5*S+1:=by
  have step:=Nat.mul_le_mul_right S (show i.val+1≤5 from i.isLt)
  rw [Nat.add_mul,Nat.one_mul] at step;omega

theorem apart (base S:ℕ) {i j:Reg} (h:i≠j):
    base+i.val*S+S≤base+j.val*S ∨ base+j.val*S+S≤base+i.val*S:=by
  have dif:i.val≠j.val:=fun e=>h (Fin.ext e)
  rcases lt_or_gt_of_ne dif with less|more
  · left;have e:=Nat.mul_le_mul_right S less;rw [Nat.succ_mul] at e;omega
  · right;have e:=Nat.mul_le_mul_right S more;rw [Nat.succ_mul] at e;omega

theorem changed (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n w ell base tab:ℕ} (deg:f.natDegree=n+1)
    (d:Reg) (x:AlgebraWord f w ell) {m out:ℤ→Bool} {regs:Reg→Option (AlgebraWord f w ell)}
    (fit:Geometry w ell (n+1) base tab) (old:View f hm deg w ell base tab m regs)
    (same:∀j:ℕ,j≤base+5*NativeJetStore.size w ell (n+1) →
      (j<base+d.val*NativeJetStore.size w ell (n+1) ∨ base+d.val*NativeJetStore.size w ell (n+1)+NativeJetStore.size w ell (n+1)≤j)  → out j=m j)
    (word:rep f hm deg out (base+d.val*NativeJetStore.size w ell (n+1)) x):
    View f hm deg w ell base tab out (Function.update regs d (some x)):=by
  let S:=NativeJetStore.size w ell (n+1)
  have early (i:ℕ) (hi:i<base):out i=m i:=same i (by omega) (Or.inl (by omega))
  refine ⟨NativeJetStore.range_frame f hm deg 1 (fun j _ hj=>early j (by have h:=fit.one;omega)) old.one,
    table_keep _ m out early fit.table old.table,?_⟩
  intro i y read
  by_cases eq_:i=d
  · subst i;rw [Function.update_self] at read;exact Option.some.inj read ▸ word
  · rw [Function.update_of_ne eq_] at read
    exact NativeJetStore.keep f hm deg y same (in_bank base S i) (apart base S eq_) (old.reg i y read)

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.changed
