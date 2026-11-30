import Paper7.NativeBarrierCarryArray
import Paper7.NativeJetZero
import Paper7.NativeJetRangeFrame

namespace Paper7.NativeBarrierCarry
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial
def seedRows (width ell e unit base:ℕ):List Row:=
  zeroRows (4*NativeJetStore.size width ell e) base++
    copyRows (NativeJetStore.size width ell e) unit base
def seedCode (width ell e unit base:Term k):Family k:=
  .seq (zeroTemplate ((Term.constant 4).times (NativeJetStore.sizeT width ell e)) base)
    (copyTemplate (NativeJetStore.sizeT width ell e) unit base)
theorem seed_printed (width ell e unit base:Term k) (v:Fin k→ℕ):
    (seedCode width ell e unit base).rows v=
      seedRows (width.eval v) (ell.eval v) (e.eval v) (unit.eval v) (base.eval v):=by
  simp only [seedCode,Family.rows,zero_template,copy_template,Term.times_value,Term.eval,
    NativeJetExpression.size_value,seedRows]

theorem seeded (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (width ell unit base:ℕ) (m:ℤ→Bool)
    (fit:unit+NativeJetStore.size width ell (n+1)≤base)
    (one:rep f hm degree m unit (1:AlgebraWord f width ell)):
    let out:=rows 0 m (seedRows width ell (n+1) unit base)
    (∀j:ℕ,j < base → out j=m j) ∧
      ∀j,rep f hm degree out (base+position j*NativeJetStore.size width ell (n+1))
        (initial (R:=AlgebraWord f width ell) j):=by
  let S:=NativeJetStore.size width ell (n+1)
  let mid:=rows 0 m (zeroRows (4*S) base)
  let out:=rows 0 mid (copyRows S unit base)
  have old:∀j:ℕ,j < base → mid j=m j:=map_old (4*S) _ _ base _ m
  have live:rep f hm degree mid unit (1:AlgebraWord f width ell):=unchanged f hm degree 1 old fit one
  have placed:rep f hm degree out base (1:AlgebraWord f width ell):=
    NativeJetStore.copied f hm degree mid unit base 1 (Or.inl fit) live
  have zero:∀j:ℕ,base≤j → j<base+4*S → mid j=false:=by
    intro j lo hi
    have bit:=(low_at mid base (4*S) 0).mp (zero_value (4*S) base m) ⟨j-base,by omega⟩
    simpa only [Nat.add_sub_of_le lo,Nat.zero_testBit] using bit
  dsimp only
  simp only [seedRows,rows_append]
  refine ⟨fun j hj=>(copy_other S unit base j mid (.inl hj)).trans (old j hj),?_⟩
  intro j
  by_cases eq:j=(false,false)
  · subst j
    simpa [position,initial,point] using placed
  · have lo:1≤position j:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>simp_all [position]
    have hi:position j<4:=by rcases j with ⟨c,b⟩;cases c <;>cases b <;>decide
    have value:initial (R:=AlgebraWord f width ell) j=0:=by
      rcases j with ⟨c,b⟩;cases c <;>cases b <;>simp_all [initial,point]
    rw [value]
    apply NativeJetStore.range_frame f hm degree (0:AlgebraWord f width ell) _
      (NativeJetMask.false_memory f hm degree width ell (base+position j*S))
    intro a ha hb
    change base+position j*S+S>a at hb
    change out a=false
    exact (copy_other S unit base a mid (Or.inr (by nlinarith))).trans (zero a (by nlinarith) (by nlinarith))

end Paper7.NativeBarrierCarry
#print axioms Paper7.NativeBarrierCarry.seeded
