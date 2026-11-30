import Paper7.NativeDfsSeed
import Paper7.NativeDfsRectangleBudget

namespace Paper7.NativeDfsBudget.Seed
open Bank Micro Rectangle Hardware NativeDfsControl WordSimulation.MultiTape CounterCode.Stmt.Emitter
  Interpreter Flat BooleanTree
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def blank (_:ℤ):Bool:=false
def memory (C n m t:ℕ):ℤ→Bool:=iterateRows (program.rows (input C n m)) blank t

theorem prepared (C n m t:ℕ):let q:=radix C n m;let ws:=weights C n;let ss:=(stackStep ws)^[t] (pushRoot n m)
    memory C n m (t+1) (size q)=true ∧ Represents q ws ss (memory C n m (t+1)):=by
  let q:=radix C n m;let ws:=weights C n
  have ok:=root_ok C n m
  induction t with
  | zero=>
    constructor
    · exact (row C n m (size q) blank le_rfl).mpr (Or.inl rfl)
    · intro a ha;have spec:=row C n m a blank ha.le
      simpa only [blank,Bool.false_eq_true,if_false,Nat.ne_of_lt ha,false_or] using spec
  | succ t ih=>
    obtain ⟨mark,reps⟩:=ih
    let ram:=memory C n m (t+1);let ss:=(stackStep ws)^[t] (pushRoot n m)
    have small:Fits q ws ss:=iter_fits ok t
    have disk:readAt (size q) ram=image q ws ss:=by
      funext a;apply propext
      constructor
      · rintro ⟨ha,yes⟩;exact (reps a ha).mp yes
      · intro yes;have lo:=floor_bound small yes;exact ⟨lo,(reps a lo).mpr yes⟩
    constructor
    · exact (row C n m (size q) ram le_rfl).mpr (Or.inl rfl)
    · intro a ha;have spec:=row C n m a ram ha.le
      change rows 0 ram (program.rows (input C n m)) a=true ↔ a=size q ∨
        (if ram (size q)=true then transition q (C*n) (readAt (size q) ram) a else _) at spec
      rw [if_pos mark,or_iff_right (Nat.ne_of_lt ha),disk,←length_weights C n,executed small] at spec
      rw [Function.iterate_succ_apply']
      exact spec

theorem eras (C n m j:ℕ):memory C n m (j+1) 0=true ↔ (stackStep (weights C n))^[j] (pushRoot n m)=[]:=
  stopped (iter_fits (root_ok C n m) j) (prepared C n m j).2

theorem complete:∃A e:ℕ,∀C n m:ℕ,∃j≤traffic (weights C n) n m,∃t,
    t≤(traffic (weights C n) n m+2)*(A*(C+n+m+1)^e) ∧
    Outcome program (input C n m) blank t (A*(C+n+m+1)^e) (memory C n m (j+1)) ∧
    (stackStep (weights C n))^[j] (pushRoot n m)=[] ∧
    ∀i≤j,Represents (radix C n m) (weights C n) ((stackStep (weights C n))^[i] (pushRoot n m))
      (memory C n m (i+1)):=by
  obtain ⟨A,e,physical_⟩:=uniform program
  refine ⟨A,e,?_⟩;intro C n m
  obtain ⟨j,fee,more,finish⟩:=first_stop (weights C n) n m
  have vals (i:Fin 3):input C n m i≤C+n+m:=by fin_cases i <;>dsimp [input] <;>omega
  obtain ⟨t,time_,out⟩:=physical_ _ (C+n+m) vals (j+1) blank rfl
    (fun i hi=>Bool.eq_false_iff.mpr (fun yes=>more i (by omega) ((eras C n m i).mp yes)))
    ((eras C n m (j+1)).mpr finish)
  exact ⟨j+1,fee,t,time_.trans (Nat.mul_le_mul_right _ (by omega)),out,finish,fun i _=>(prepared C n m i).2⟩

end Paper7.NativeDfsBudget.Seed
#print axioms Paper7.NativeDfsBudget.Seed.complete
