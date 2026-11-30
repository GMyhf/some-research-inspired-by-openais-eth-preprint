import Paper7.NativePacketCanonicalFile
import Paper7.CircuitOraclePhysicalCapture

/-! An ordinary source compiler prepares the actual file of a fixed
oracle machine. The clock includes the compiler, the physical control
transfer, and all steps of the given oracle execution. -/
namespace Paper7.NativePhysicalSlots.File
open WordSimulation WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages

theorem before_oracle (D:Decider) (out:Fin D.k) (F:Input→Input) (c d:ℕ)
    (prepare:PrintsWithin D out F (fun n=>c*(n+1)^d)) (M:Relativized.Machine q k) (oracle:Word→Bool) (a b:ℕ):
    ∃A e:ℕ,∀(x:Input) (u:ℕ),u≤a*((F x).1+1)^b→M.command (M.execute oracle 0 (M.initial (F x)) u)=.halt→
    ∃t≤A*(x.1+1)^e,let T:=Relativized.Handoff.call D out M;let S:=T.execute oracle 0 (T.initial x) t
      T.command S=.halt ∧ ∀i,S.head (Preparation.slot out i)=(M.execute oracle 0 (M.initial (F x)) u).head i ∧
        S.tape (Preparation.slot out i)=(M.execute oracle 0 (M.initial (F x)) u).tape i:=by
  let P:=fun n=>c*(n+1)^d;let Q:=fun n=>n+P n
  let fee:=fun n=>P n+1+a*(Q n+1)^b
  have cost:PolyBound fee:=by
    unfold fee P Q
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,h,charge⟩:=cost;refine ⟨A,h,?_⟩;intro x u hu done_
  obtain ⟨t₀,price,halt,head,cells⟩:=prepare x
  obtain ⟨t,ht,ready,seen⟩:=Relativized.Handoff.captured D out M oracle x (F x) t₀ u halt head cells done_
  have length_:(F x).1≤Q x.1:=Decoder.size (prepare x)
  have second:u≤a*(Q x.1+1)^b:=hu.trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (Nat.add_le_add_right length_ 1) b))
  have first_:t₀≤P x.1:=price
  have total:t≤fee x.1:=by change t≤P x.1+1+a*(Q x.1+1)^b;omega
  exact ⟨t,total.trans (charge x.1),ready,seen⟩
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.before_oracle
