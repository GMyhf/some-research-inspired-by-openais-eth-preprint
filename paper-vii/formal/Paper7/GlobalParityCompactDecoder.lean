import Paper7.GlobalParityCompactObservations

/-! The small-ambiguity decoder reads the total-parity bit and scans all
the original XOR coordinates. Its exact-count output has length zero,
one or two. The decision variant always emits one occupied output cell. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl.Files NativeBinary NativePhysicalSlots.Stream PermissionBarePhysicalField PermissionBareRecordRelation
open QuadraticVerifier.RankReduction.Tape GlobalParityBinaryQuadratic
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open scoped Classical
def samples (a:Fin (n+1)→F):Word:=List.ofFn (fun j=>bit (a j))
def firstFlag:Rel 1:=.read (.constant 0)
def tailFlag:Rel 1:=.ex (.var 0) (.and (.not (.pure_ (.eq index (.constant 0)))) (.read index))
def verdictFlag:Rel 1:=.or firstFlag tailFlag
def secondFlag:Rel 1:=.and (.not firstFlag) tailFlag
theorem two_bits:(2:ℕ).bits=[false,true]:=by
  change (2*1:ℕ).bits=_;rw [Nat.bit0_bits 1 (by decide),Nat.one_bits]
def countPlan:Plan 1:=.seq (.guard_ verdictFlag (put (fixed true))) (.guard_ secondFlag (put (fixed false)))
theorem nonzero_bit (x:F):bit x=true↔x≠0:=by rcases GlobalParityCoordinates.bit x with h|h <;>rw [h] <;>decide
theorem sample_cell (a:Fin (n+1)→F) (j:Fin (n+1)):
    memory (samples a) (j.val:ℕ)=bit (a j):=by
  rw [memory_at _ ⟨j.val,by change _<(List.ofFn _).length;rw [List.length_ofFn];exact j.isLt⟩];simp only [samples,List.get_eq_getElem,List.getElem_ofFn]
theorem flags_ (a:Fin (n+1)→F):
    let v:=fun _:Fin 1=>(samples a).length;let m:=memory (samples a);let C:=(samples a).length+1
    (firstFlag.holds v m C↔a 0≠0) ∧ (tailFlag.holds v m C↔∃j:Fin n,a j.succ≠0):=by
  have N:(samples a).length=n+1:=List.length_ofFn
  let m:=memory (samples a)
  constructor
  · change (0<(samples a).length+1 ∧ m (0:ℕ)=true)↔_
    rw [show m (0:ℕ)=bit (a 0) from sample_cell a 0,nonzero_bit];simp
  · change (∃j<(samples a).length,j≠0 ∧ j<(samples a).length+1 ∧ m (j:ℕ)=true) ↔_
    rw [N]
    constructor
    · rintro ⟨j,hi,nz,_,yes_⟩;let k:Fin n:=⟨j-1,by omega⟩
      have num:k.succ.val=j:=by change j-1+1=j;omega
      refine ⟨k,(nonzero_bit _).mp ?_⟩;rw [←sample_cell,num];exact yes_
    · rintro ⟨j,yes_⟩;have hi:=j.isLt
      exact ⟨j.succ.val,j.succ.isLt,by change j.val+1≠0;omega,by omega,(sample_cell _ _).trans ((nonzero_bit _).mpr yes_)⟩
theorem compact_decoder {α:Type} (n:α→ℕ) (a:(z:α)→Fin (n z+1)→F):
    Prints (fun z=>samples (a z)) (fun z=>NativeJetBinaryPower.binary (GlobalParitySmallSupport.decode (a z))) ∧
    Prints (fun z=>samples (a z)) (fun z=>[decide (GlobalParitySmallSupport.decode (a z)≠0)]):=by
  have result (z:α):
      let x:=a z;let v:=fun _:Fin 1=>(samples x).length;let m:=memory (samples x);let C:=(samples x).length+1
      text_ C m C countPlan v=NativeJetBinaryPower.binary (GlobalParitySmallSupport.decode x) ∧
      text_ C m C (put verdictFlag) v=[decide (GlobalParitySmallSupport.decode x≠0)]:=by
    let x:=a z;let v:=fun _:Fin 1=>(samples x).length;let m:=memory (samples x);let C:=(samples x).length+1
    obtain ⟨first_,later⟩:=flags_ x
    change text_ C m C countPlan v=NativeJetBinaryPower.binary (GlobalParitySmallSupport.decode x) ∧ text_ C m C (put verdictFlag) v=[decide (GlobalParitySmallSupport.decode x≠0)]
    have vr:verdictFlag.holds v m C↔x 0≠0 ∨ ∃j:Fin (n z),x j.succ≠0:=or_congr first_ later
    have sr:secondFlag.holds v m C↔¬(x 0≠0) ∧ ∃j:Fin (n z),x j.succ≠0:=and_congr (not_congr first_) later
    have split_:text_ C m C countPlan v=
        (if verdictFlag.holds v m C then [true] else [])++(if secondFlag.holds v m C then [false] else []):=by
      simp only [countPlan,text_,put,yes_,if_true,NativePhysicalSlots.Stream.fixed_,Bool.false_eq_true,decide_true,decide_false]
    rw [split_,one_];simp only [vr,sr,GlobalParitySmallSupport.decode]
    by_cases f:x 0≠0 <;>by_cases l:∃j:Fin (n z),x j.succ≠0 <;>simp [f,l,NativeJetBinaryPower.binary,Nat.zero_bits,Nat.one_bits,two_bits]
  exact ⟨primitive _ _ countPlan (fun z=>(result z).1),primitive _ _ (put verdictFlag) (fun z=>(result z).2)⟩
#print axioms compact_decoder
end Paper7.GlobalParityMoment
end
