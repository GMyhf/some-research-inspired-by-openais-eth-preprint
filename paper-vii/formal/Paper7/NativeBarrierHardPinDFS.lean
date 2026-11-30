import Paper7.NativeBarrierHardPinChoices
import Paper7.FinitePrecisionAddressWriter

namespace Paper7.NativeHardPins.Choices
open CircuitEncoding
open scoped BigOperators
structure Scan where
  result:List Bool
  steps:ℕ
  leaves:ℕ

def run (W:ℕ) (leaf:RAM.Bank→Bool×ℕ):(xs:List (Fin w))→RAM.Bank→Scan
  | [],m=>let t:=leaf m;⟨BitStream.low W t.1.toNat [],t.2+4*W+2,1⟩
  | i::xs,m=>
    let l:=run W leaf xs (RAM.store m i.val false)
    let r:=run W leaf xs (RAM.store m i.val true)
    let s:=BitStream.runRipple W l.result r.result false []
    ⟨s.tape,l.steps+r.steps+s.reads+s.writes+s.gates+8,l.leaves+r.leaves⟩

def answers (leaf:RAM.Bank→Bool×ℕ) (xs:List (Fin w)) (m:RAM.Bank):ℕ:=
  ∑a:Fin xs.length→Bool,(leaf (install m xs a)).1.toNat

theorem decomposition (leaf:RAM.Bank→Bool×ℕ) (v:Fin w) (xs:List (Fin w)) (m:RAM.Bank):
    answers leaf (v::xs) m=answers leaf xs (RAM.store m v.val false)+answers leaf xs (RAM.store m v.val true):=by
  let f:(Fin (xs.length+1)→Bool)→ℕ:=fun a=>(leaf (install m (v::xs) a)).1.toNat
  change (∑a:Fin (xs.length+1)→Bool,f a)=_
  rw [←(Fin.consEquiv (fun _:Fin (xs.length+1)=>Bool)).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool]
  exact Nat.add_comm _ _

theorem returned (W:ℕ) (leaf:RAM.Bank→Bool×ℕ) (xs:List (Fin w)) (m:RAM.Bank):
    (run W leaf xs m).result=BitStream.low W (answers leaf xs m) [] ∧ (run W leaf xs m).leaves=2^xs.length:=by
  induction xs generalizing m with
  | nil=>simp [run,answers,install]
  | cons v vs ih=>
    have l:=ih (RAM.store m v.val false);have r:=ih (RAM.store m v.val true)
    constructor
    · change (BitStream.runRipple W (run W leaf vs (RAM.store m v.val false)).result (run W leaf vs (RAM.store m v.val true)).result false []).tape=_
      rw [l.1,r.1,BitStream.indexed_add,decomposition];rfl
    · change (run W leaf vs (RAM.store m v.val false)).leaves+(run W leaf vs (RAM.store m v.val true)).leaves=2^(vs.length+1)
      rw [l.2,r.2,pow_succ];omega

theorem cost (W G:ℕ) (leaf:RAM.Bank→Bool×ℕ) (budget:∀m,(leaf m).2≤G) (xs:List (Fin w)) (m:RAM.Bank):
    (run W leaf xs m).steps+(8*W+8)≤2^xs.length*(G+12*W+10):=by
  induction xs generalizing m with
  | nil=>have h:=budget m;simp only [run,List.length_nil,pow_zero,one_mul];omega
  | cons v vs ih=>
    have l:=ih (RAM.store m v.val false);have r:=ih (RAM.store m v.val true)
    simp only [run,BitStream.ripple_trace,List.length_cons,pow_succ]
    rw [Nat.mul_right_comm (2^vs.length) 2 (G+12*W+10)];omega

theorem range (leaf:RAM.Bank→Bool×ℕ) (xs:List (Fin w)) (m:RAM.Bank):answers leaf xs m≤2^xs.length:=by
  unfold answers
  calc
    _≤∑_a:Fin xs.length→Bool,1:=Finset.sum_le_sum (fun a _=>by cases (leaf (install m xs a)).1 <;>decide)
    _=_:=by simp

end Paper7.NativeHardPins.Choices
#print axioms Paper7.NativeHardPins.Choices.returned
#print axioms Paper7.NativeHardPins.Choices.cost

