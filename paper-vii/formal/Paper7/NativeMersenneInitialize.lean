import Paper7.NativeMersenneRegisterExecution

/-! Initialize all working registers from the original stored unit and
generate the multiplication table from the actual monic coefficients. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy PermissionJetRingRegisters PermissionJetProductCell Polynomial
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Polynomial

def initRegs (S:Slots k):List Reg→Family k
  | []=>.empty
  | i::ds=>.seq (loadOne S i) (initRegs S ds)

def installed {A:Type*} [One A] (ds:List Reg) (old:Reg→Option A) (i:Reg):Option A:=
  if i∈ds then some 1 else old i

theorem install (S:Slots k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (ed:S.e.eval v=n+1) (fit:Geometry (S.w.eval v) (S.ell.eval v) (n+1) (S.base.eval v) (S.table.eval v))
    (ds:List Reg) (m:ℤ→Bool) (regs:Reg→Option (AlgebraWord f (S.w.eval v) (S.ell.eval v)))
    (old:View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v) m regs):
    View f hm deg (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v)
      (rows 0 m ((initRegs S ds).rows v)) (installed ds regs):=by
  induction ds generalizing m regs with
  | nil=>simpa only [initRegs,Family.rows,installed,List.not_mem_nil,if_false] using old
  | cons i ds ih=>
    have same:installed (i::ds) regs=installed ds (Function.update regs i (some 1)):=by
      funext j;by_cases a:j=i <;>by_cases b:j∈ds <;> simp [installed,a,b,Function.update]
    rw [same,initRegs,Family.rows,rows_append]
    exact ih _ _ (prepared_one S v f hm deg ed fit old i)

def start (w ell n K:Term k):Slots k:=
  let e:=n.plus (.constant 1)
  ⟨w,ell,e,(Term.constant 2).times K,K,K.plus (.constant 1),NativeJetBinaryPower.tableT w ell e (.constant 0),
    NativeJetBinaryPower.zeroT w ell e (.constant 0)⟩

def load (w ell n K:Term k):Family k:=
  .seq (NativeJetBinaryPower.prepareT w ell n (.constant 0)) (initRegs (start w ell n K) (List.finRange 5))

def payload (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1) (w ell:ℕ):List Bool:=
  NativeJetBinaryPower.sourceFile ell (array f hm deg (1:AlgebraWord f w ell))
    (TruncatedProbeMenu.reduce w∘PermissionCompanionPolynomial.coeffs (n:=n) f) []

theorem fits (w ell n K:Term k) (v:Fin k→ℕ):
    let S:=start w ell n K
    Geometry (w.eval v) (ell.eval v) (n.eval v+1) (S.base.eval v) (S.table.eval v):=by
  dsimp only;constructor <;>
    simp only [start,NativeJetBinaryPower.zeroT,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,
      Term.plus,Term.eval,Bin.eval,Term.times_value,NativeJetStore.size,Nat.zero_add] <;>omega

theorem initialized (w ell n K:Term k) (v:Fin k→ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic)
    (degree:f.natDegree=n.eval v+1):
    let S:=start w ell n K
    View f hm degree (w.eval v) (ell.eval v) (S.base.eval v) (S.table.eval v)
      (rows 0 (memory (payload f hm degree (w.eval v) (ell.eval v))) ((load w ell n K).rows v)) (tracked (fun _=>1)):=by
  let S:=start w ell n K
  let xs:=payload f hm degree (w.eval v) (ell.eval v)
  let m:=rows 0 (memory xs) (NativeJetBinaryPower.prepare (w.eval v) (ell.eval v) (n.eval v) 0)
  have done_:=NativeJetBinaryPower.prepared f hm degree (1:AlgebraWord f (w.eval v) (ell.eval v)) []
  have tab:S.table.eval v=NativeJetBinaryPower.tableBase (w.eval v) (ell.eval v) (n.eval v+1) 0:=by
    simp only [S,start,NativeJetBinaryPower.tableT,NativeJetBinaryPower.tableBase,NativeJetBinaryPower.sizeT,
      NativeJetBinaryPower.size,Term.times_value,Term.plus,Term.eval,Bin.eval]
  have empty_:View f hm degree (S.w.eval v) (S.ell.eval v) (S.base.eval v) (S.table.eval v) m (fun _=>none):=
    ⟨done_.2.1,tab ▸ done_.2.2.2,fun _ _ h=>by cases h⟩
  have rv:=install S v f hm degree rfl (fits w ell n K v) (List.finRange 5) m _ empty_
  have end_:installed (List.finRange 5) (fun _=>none)=tracked (fun _=>(1:AlgebraWord f (w.eval v) (ell.eval v))):=by
    funext i;simp only [installed,List.mem_finRange,if_true,tracked]
  rw [end_] at rv;dsimp only;simp only [load,Family.rows,rows_append,NativeJetBinaryPower.prepare_rows];exact rv

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.initialized
