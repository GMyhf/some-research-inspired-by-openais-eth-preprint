import Paper7.NativeJetStore
import Paper7.AlgebraPermissionJetRingOne

namespace Paper7.NativeBarrierPower
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial
def at_ (width ell e base i:ℕ):ℕ:=base+i*NativeJetStore.size width ell e
def file (width ell e base count:ℕ):List Row:=
  (List.range count).flatMap (fun i=>PermissionJetLinearCells.full true width (ell*e)
    (at_ width ell e base i) (at_ width ell e base i) (at_ width ell e base (i+1)))

theorem generated (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (width ell base:ℕ) (m:ℤ→Bool) (unit:rep f hm degree m base (1:AlgebraWord f width ell)) (count:ℕ):
    let out:=rows 0 m (file width ell (n+1) base count)
    (∀j:ℕ,j < base → out j=m j) ∧
      ∀i≤count,rep f hm degree out (at_ width ell (n+1) base i) ((2:AlgebraWord f width ell)^i):=by
  let S:=NativeJetStore.size width ell (n+1)
  induction count with
  | zero=>
    refine ⟨fun _ _=>rfl,?_⟩
    intro i hi
    have eq:i=0:=by omega
    subst i
    simpa only [file,List.range_zero,List.flatMap_nil,rows,at_,Nat.zero_mul,Nat.add_zero,pow_zero] using unit
  | succ count ih=>
    let mid:=rows 0 m (file width ell (n+1) base count)
    have fit:at_ width ell (n+1) base count+width*(ell*(n+1))≤at_ width ell (n+1) base (count+1):=by
      unfold at_ NativeJetStore.size
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have step:=PermissionJetRingRegisters.linear f hm degree true mid
      (at_ width ell (n+1) base count) (at_ width ell (n+1) base count) (at_ width ell (n+1) base (count+1))
      ((2:AlgebraWord f width ell)^count) (2^count) fit fit (ih.2 count le_rfl) (ih.2 count le_rfl)
    have more:file width ell (n+1) base (count+1)=file width ell (n+1) base count++
        PermissionJetLinearCells.full true width (ell*(n+1)) (at_ width ell (n+1) base count)
          (at_ width ell (n+1) base count) (at_ width ell (n+1) base (count+1)):=by
      simp only [file,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [more,rows_append]
    refine ⟨fun j hj=>(step.1 j (by unfold at_;omega)).trans (ih.1 j hj),?_⟩
    intro i hi
    by_cases eq:i=count+1
    · subst i
      have val:act true ((2:AlgebraWord f width ell)^count) (2^count)=2^(count+1):=by
        rw [act,if_pos rfl,pow_succ]
        ring
      exact val ▸ step.2
    · have lt:i≤count:=by omega
      apply unchanged f hm degree _ step.1 _ (ih.2 i lt)
      have order:=Nat.mul_le_mul_right S (show i+1≤count+1 by omega)
      change base+i*S+S≤base+(count+1)*S
      nlinarith

def atT (width ell e base i:Term k):Term k:=base.plus (i.times (NativeJetStore.sizeT width ell e))
def family (width ell e base count:Term k):Family k:=
  let i:Term (k+1):=.var (Fin.last k)
  let old:=atT width.up ell.up e.up base.up i
  .each count (PermissionJetLinearPrint.fullT true width.up (ell.up.times e.up) old old
    (atT width.up ell.up e.up base.up (i.plus (.constant 1))))

theorem printed (width ell e base count:Term k) (v:Fin k→ℕ):
    (family width ell e base count).rows v=file (width.eval v) (ell.eval v) (e.eval v) (base.eval v) (count.eval v):=by
  simp only [family,Family.rows,PermissionJetLinearPrint.printed,atT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    NativeJetStore.sizeT,NativeJetStore.size,Term.lifted,extend,Fin.lastCases_last,file,at_]

end Paper7.NativeBarrierPower
#print axioms Paper7.NativeBarrierPower.generated
#print axioms Paper7.NativeBarrierPower.printed
