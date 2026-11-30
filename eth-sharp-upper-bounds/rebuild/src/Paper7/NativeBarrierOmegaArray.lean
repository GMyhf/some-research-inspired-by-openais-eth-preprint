import Paper7.NativeBarrierOmegaExpression
import Paper7.NativeJetExpressionArray
import Paper7.NativeBarrierCarryLoop

namespace Paper7.NativeBarrierOmega
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open NativeBarrierCarry (coordinate position offset bank)
open scoped Polynomial

def keys (w ell e kernelAt bits unit count i:Term k):Key→Term k:=
  Sum.elim (fun j=>offset kernelAt w ell e (position j))
    (Sum.elim (fun side=>bits.plus ((i.plus (if side then count else .constant 0)).times (NativeJetStore.sizeT w ell e)))
      (fun _=>unit))
def quad (w ell e tableAt kernelAt bits unit count i dest:Term k):Family k:=
  NativeJetExpression.array (fun j=>pair (coordinate j)) w ell e tableAt
    (keys w ell e kernelAt bits unit count i) (bank dest w ell e i) 4

theorem quad_value (w ell e tableAt kernelAt bits unit count i dest:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1) (ed:e.eval v=n+1)
    (m:ℤ→Bool) (K:Bool×Bool→AlgebraWord f (w.eval v) (ell.eval v)) (b:Bool→Bool)
    (small:i.eval v<count.eval v)
    (kernelFit:kernelAt.eval v+4*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dest.eval v)
    (bitsFit:bits.eval v+2*count.eval v*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dest.eval v)
    (unitFit:unit.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤dest.eval v)
    (tableFit:tableAt.eval v+w.eval v*((n+1)*(n+1)*(n+1))≤dest.eval v)
    (kernels:∀j:Bool×Bool,rep f hm degree m (kernelAt.eval v+position j*NativeJetStore.size (w.eval v) (ell.eval v) (n+1)) (K j))
    (flags:∀side,rep f hm degree m (bits.eval v+(i.eval v+(if side then count.eval v else 0))*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
      (if b side then (1:AlgebraWord f (w.eval v) (ell.eval v)) else 0))
    (one:rep f hm degree m (unit.eval v) (1:AlgebraWord f (w.eval v) (ell.eval v)))
    (tc:tableHolds m (n+1) (tableAt.eval v) (table (n:=n) f (w.eval v))):
    let out:=rows 0 m ((quad w ell e tableAt kernelAt bits unit count i dest).rows v)
    (∀j:ℕ,j < dest.eval v+4*i.eval v*NativeJetStore.size (w.eval v) (ell.eval v) (n+1) → out j=m j) ∧
      ∀j:Bool×Bool,rep f hm degree out (dest.eval v+(4*i.eval v+position j)*NativeJetStore.size (w.eval v) (ell.eval v) (n+1))
        (formula K (b false) j.1*formula K (b true) j.2):=by
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (n+1)
  let key:=keys w ell e kernelAt bits unit count i
  let dst:=bank dest w ell e i
  have dstval:dst.eval v=dest.eval v+4*i.eval v*S:=by
    simp only [dst,NativeBarrierCarry.bank,Term.plus,Term.times_value,Term.eval,Bin.eval,
      NativeJetExpression.size_value,ed,S]
  have position_lt (j:Bool×Bool):position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  have keyval (j:Key):(key j).eval v=match j with
      | .inl u=>kernelAt.eval v+position u*S
      | .inr (.inl side)=>bits.eval v+(i.eval v+(if side then count.eval v else 0))*S
      | .inr (.inr _)=>unit.eval v:=by
    cases j with
    | inl u=>simp only [key,keys,Sum.elim_inl,NativeBarrierCarry.offset_value,ed,S]
    | inr u=>cases u with
      | inl side=>cases side <;>simp only [key,keys,Sum.elim_inr,Sum.elim_inl,Bool.false_eq_true,if_false,if_true,
          Term.plus,Term.times_value,Term.eval,Bin.eval,NativeJetExpression.size_value,ed,S]
      | inr _=>rfl
  have fit:∀j,(key j).eval v+S≤dst.eval v:=by
    intro j;rw [keyval,dstval]
    cases j with
    | inl u=>have pos:=position_lt u;change kernelAt.eval v+4*S≤dest.eval v at kernelFit;nlinarith
    | inr u=>cases u with
      | inl side=>change bits.eval v+2*count.eval v*S≤dest.eval v at bitsFit;cases side <;>simp only [Bool.false_eq_true,if_false,if_true] <;>nlinarith
      | inr _=>
        change unit.eval v+S≤dest.eval v+4*i.eval v*S
        change unit.eval v+S≤dest.eval v at unitFit
        omega
  have data_:∀j,rep f hm degree m ((key j).eval v) (values K b j):=by
    intro j;rw [keyval];cases j with
    | inl u=>exact kernels u
    | inr u=>cases u with
      | inl side=>exact flags side
      | inr _=>exact one
  have given:=NativeJetExpression.array_value (fun j=>pair (coordinate j)) w ell e tableAt key dst v f hm degree ed m
    (values K b) fit (by rw [dstval];exact tableFit.trans (Nat.le_add_right _ _)) data_ tc 4
  rw [dstval] at given
  refine ⟨given.1,?_⟩
  intro j
  have same:coordinate (position j)=j:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
  have result:=given.2 (position j) (position_lt j)
  rw [NativeJetExpression.index_value,dstval,ed,same,pair_value] at result
  have addr:dest.eval v+4*i.eval v*S+position j*S=dest.eval v+(4*i.eval v+position j)*S:=by ring
  rw [addr] at result
  exact result

end Paper7.NativeBarrierOmega
#print axioms Paper7.NativeBarrierOmega.quad_value
