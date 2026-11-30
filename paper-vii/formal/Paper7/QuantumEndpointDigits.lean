import Paper7.DNNFExplicitPinnedBinary
import Paper7.CircuitBlocksBoundaryPlainPlan
import Paper7.NativePhysicalStreamBytes

/-! Print a compact direct endpoint from public numeric counters
without an advice table of powers. Actual bounded odd-divisor tests
select the binary places in descending order, including leading zero
bits in a complete endpoint field. -/
noncomputable section
namespace Paper7.QuantumEndpointDigits
open WordSimulation WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public
open NativePhysicalSlots.Stream PermissionBareRecordRelation
open CircuitEncoding.Code DNNF.Explicit.PinnedFile
open scoped Classical
def backward (n:Term k):Term (k+1):=(n.up.minus (.constant 1)).minus index
def numeral (n x:Term k):Plan k:=
  times n (.guard_ (.pure_ (dyadicTest (backward n))) (put (.pure_ (maskTest (backward n) x.up))))
theorem binary (n x:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (U C:ℕ)
    (fit:x.eval v<n.eval v) (window:n.eval v≤U):
    text_ U m C (numeral n x) v=CircuitEncoding.Code.field (BitStream.addressWidth (n.eval v)) (x.eval v):=by
  let N:=n.eval v;let X:=x.eval v;let B:=BitStream.addressWidth N
  let pull:=fun d:ℕ=>if dyadic d then [decide ((maskTest (.constant d:Term k) x).holds v)] else []
  have digit (j:ℕ):pull (slots j)=[X.testBit j]:=by
    rw [show pull (slots j)=(if dyadic (slots j) then _ else []) from rfl,if_pos (dyadic_slots j)]
    exact congrArg (fun b=>[b]) (determined _ _ (mask_correct (.constant (slots j)) x v rfl))
  have at_ (j:ℕ): (backward n).eval (extend v j)=N-1-j:=by
    simp only [backward,Term.minus,Term.eval,Bin.eval,Term.lifted,index_value];rfl
  have per (j:ℕ):text_ U m C (.guard_ (.pure_ (dyadicTest (backward n))) (put (.pure_ (maskTest (backward n) x.up)))) (extend v j)=pull (N-1-j):=by
    let d:=N-1-j
    have test:(dyadicTest (backward n)).holds (extend v j)↔dyadic d:=by rw [tested_width,at_]
    change (if (dyadicTest (backward n)).holds (extend v j) then _ else [])=_
    by_cases yes_:dyadic d
    · rw [if_pos (test.mpr yes_),one_];change [decide _]=if dyadic d then _ else [];rw [if_pos yes_]
      obtain ⟨l,dl⟩:=(power_iff d).mp yes_
      have s:=mask_correct (backward n) x.up (extend v j) ((at_ j).trans dl)
      have q:=mask_correct (.constant d:Term k) x v dl
      rw [Term.lifted] at s
      exact congrArg (fun b=>[b]) (propext (s.trans q.symm) ▸ rfl)
    · rw [if_neg (mt test.mp yes_)];exact (if_neg yes_).symm
  have base:x.eval v<2^B:=fit.trans_le (Nat.le_pow_clog (by decide) _)
  rw [numeral,repeat_ _ _ _ _ _ _ window]
  change (List.range N).flatMap _=_
  have step_: (List.range N).flatMap (fun j=>text_ U m C (.guard_ (.pure_ (dyadicTest (backward n))) (put (.pure_ (maskTest (backward n) x.up)))) (extend v j))=
      ((List.range N).reverse).flatMap pull:=by
    rw [←reverse_coordinates,List.flatMap_map];apply List.flatMap_congr;intro j _;exact per j
  rw [step_,field_digits B X base]
  have hits:((List.range N).reverse).flatMap pull=(dyads N).reverse.flatMap (fun d=>[decide ((maskTest (.constant d:Term k) x).holds v)]):=by
    rw [show (dyads N).reverse=((List.range N).reverse.filter (fun i=>decide (dyadic i))) from List.filter_reverse.symm]
    exact list_guards .. 
  rw [hits,scales N (by omega),←List.map_reverse,List.flatMap_map,←singletons]
  apply List.flatMap_congr;intro j _
  exact (if_pos (dyadic_slots j) : pull (slots j)=_).symm.trans (digit j)
#print axioms binary
end Paper7.QuantumEndpointDigits
end
