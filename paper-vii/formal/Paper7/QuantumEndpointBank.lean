import Paper7.QuantumDateMarks
import Paper7.NativeUnaryHeaderFormula

/-! Protect the original gate and boundary bytes and expose the real
prefix counts and side marks in the same memory. Every location below
is a polynomial in the actual input length and measured counters. -/
namespace Paper7.QuantumEndpointBank
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumNetwork QuantumIncidenceBank QuantumGateFlags
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def L:Term 1:=.var 0
def shared:Family 1:=NativeFamilySubcall.code joint (fun _=>L) L (.constant 0) L end_
def bound:Term 1:=L.plus end_
def grid (l:Term k):Term k:=((l.plus l).plus (.constant 1)).plus (l.plus (.constant 1))
def roof (l:Term k):Term k:=(grid l).plus ((l.plus (.constant 1)).times (l.plus (.constant 1)))
def rank_ (l t r:Term k):Term k:=l.plus (((grid l).plus (t.times (l.plus (.constant 1)))).plus r)
def mark_ (l t u:Term k) (s:Bool):Term k:=(l.plus (roof l)).plus (addr l t s u)
def readM (gs:List (Gate n)) (x z:Basis n):ℤ→Bool:=let bs:=write gs x z
  rows 0 (memory bs) (shared.rows (fun _=>bs.length))
theorem rank_address (l t r:Term k) (v:Fin k→ℕ):
    (rank_ l t r).eval v=l.eval v+atCount (l.eval v) (t.eval v) (r.eval v):=by
  simp only [rank_,grid,atCount,PermissionExposedShiftMachine.spot,Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Term.plus,Term.times_value,Term.eval,Bin.eval];omega
theorem roof_address (l:Term k) (v:Fin k→ℕ):
    (roof l).eval v=boundary.eval (fun _:Fin 1=>l.eval v):=by
  simp only [roof,grid,boundary,PermissionBarePrefixMachine.gridA,PermissionBarePrefixMachine.base,PermissionBarePrefixMachine.unitA,PermissionBarePrefixMachine.wide,lengthT,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem mark_address (l t u:Term k) (s:Bool) (v:Fin k→ℕ):
    (mark_ l t u s).eval v=l.eval v+(boundary.eval (fun _:Fin 1=>l.eval v)+cell (l.eval v) (t.eval v) s.toNat (u.eval v)):=by
  simp only [mark_,addr,cell,Term.plus,Term.times_value,Term.eval,Bin.eval,roof_address,Nat.add_assoc]
theorem covered (l a r:ℕ) (ha:a≤l) (hr:r≤l):atCount l a r<boundary.eval (fun _:Fin 1=>l):=by
  simp only [atCount,PermissionExposedShiftMachine.spot,Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero,boundary,PermissionBarePrefixMachine.gridA,PermissionBarePrefixMachine.wide,PermissionBarePrefixMachine.unitA,PermissionBarePrefixMachine.base,Term.plus,Term.times_value,Term.eval,Bin.eval,lengthT]
  have h:=Nat.mul_le_mul_right (l+1) ha;rw [Nat.succ_mul l (l+1)];omega
theorem content (gs:List (Gate n)) (x z:Basis n):
    let bs:=write gs x z;let l:=bs.length;let v:=fun _:Fin 1=>l;let m:=readM gs x z
    agree l m (memory bs) ∧
    (∀(a r:ℕ), a ≤ l → r ≤ l → m (l+atCount l a r:ℕ)=decide (r=stages (gs.take a))) ∧
    ∀t:ℕ,t<l→∀(s:Bool)(i:Fin n),m (l+(boundary.eval v+cell l t s.toNat i.val):ℕ)=mark gs t s i.val:=by
  let bs:=write gs x z;let l:=bs.length;let v:=fun _:Fin 1=>l;let init:=memory bs
  have src:view init 0 l=bs:=by simpa only [List.nil_append,List.append_nil,List.length_nil] using PermissionExposedInputFile.at_slice [] bs []
  obtain ⟨save,load⟩:=NativeFamilySubcall.value joint (fun _=>L) L (.constant 0) L end_ v init bs rfl (Nat.zero_add l ▸ le_rfl) src
  obtain ⟨ra,ma⟩:=seeds gs x z;dsimp only;refine ⟨save,?_,?_⟩
  · intro a r ha hr;have fit:=covered l a r ha hr
    have room:atCount l a r≤end_.eval v:=le_trans fit.le (Nat.le_add_right _ _)
    exact (load _ (room.trans_lt (NativeFamilySubcall.live_bound ..))).trans (ra _ _ ha hr)
  · intro t ht s i;have lim:=safe gs x z t ht s i
    have room:boundary.eval v+cell l t s.toNat i.val≤end_.eval v:=Nat.add_le_add_left lim.le _
    exact (load _ (room.trans_lt (NativeFamilySubcall.live_bound ..))).trans (ma _ ht _ _)
#print axioms content
end Paper7.QuantumEndpointBank
