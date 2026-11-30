import Paper7.AlgebraPermissionExposedNativeSlots
import Paper7.PermissionBareLayoutFile

/-! A compact host address uses the core pointer width plus one fixed
additive constant. Its capacity follows from the original linear seat
bound and the actual three-literal source restriction. -/
set_option maxRecDepth 8192
namespace Paper7.PermissionExposedNativeHostWidth
open DefinitionalCNF PermissionIndexedFile PermissionDiagonalOrder PermissionExposedGeometry
  PermissionExposedRawLayoutFile PermissionExposedFirstFit PermissionBareVacantProgram PermissionBarePortLookup
  PermissionBareLayoutContinuation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical

def price:=3*(2^131072+2*PermissionUniversalLinearSize.constant)
def overhead:=Nat.clog 2 (7*price)
def width_:Term 7:=(Term.var 0).plus (.constant overhead)
theorem literal_bound {n:ℕ} (G:CNF (Fin n)) (three:∀c∈G,c.length≤3):total G≤3*G.length:=by
  induction G with
  | nil=>exact Nat.zero_le _
  | cons c G ih=>
    have head:=three c (List.mem_cons_self ..)
    have tail_:=ih (fun d hd=>three d (List.mem_cons_of_mem c hd))
    change c.length+total G≤3*(G.length+1);omega

theorem exact_rows {n:ℕ} (G:CNF (Fin n)):rows_.eval (env G)=PermissionExposedRun.total G:=by
  obtain ⟨_,q,r,_,_⟩:=fields G
  have array:=(PermissionBareRecordState.sizes (env G)).2.1
  rw [q,r] at array
  rw [rows_,Term.times_value,array]
  change 4*((4096*bins_ G)*(4096*bins_ G)*slots_ G)=_
  have same:=PermissionExposedAllocationBudget.identity (s G) (m G)
  change slots_ G*(bins_ G)^2*(4*64^4)=PermissionExposedRun.total G at same
  apply Eq.trans _ same;ring

theorem fits {n:ℕ} (G:CNF (Fin n)) (three:∀c∈G,c.length≤3):rows_.eval (env G)≤2^width_.eval (env G):=by
  let v:=env G;let B:=width n G.length
  have pre:=PermissionExposedGeometry.linear G
  rw [mass_eq,Fintype.card_fin,measured] at pre
  have r:rows_.eval v≤price*(n+G.length+2*total G+2):=(exact_rows G).le.trans pre
  have H:=literal_bound G three
  have size: n+G.length+2*total G+2≤7*(n+G.length+1):=by omega
  have lim:rows_.eval v≤(7*price)*(n+G.length+1):=
    r.trans ((Nat.mul_le_mul_left price size).trans_eq (by ring))
  have a:7*price≤2^overhead:=Nat.le_pow_clog (by decide) _
  have b:n+G.length+1≤2^B:=Nat.le_pow_clog (by decide) _
  have w:width_.eval v=B+overhead:=rfl
  change rows_.eval v≤2^width_.eval v
  rw [w,pow_add,Nat.mul_comm]
  exact lim.trans (Nat.mul_le_mul a b)

#print axioms fits
end Paper7.PermissionExposedNativeHostWidth
