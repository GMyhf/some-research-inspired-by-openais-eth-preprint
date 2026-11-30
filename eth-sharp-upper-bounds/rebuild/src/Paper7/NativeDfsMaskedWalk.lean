import Paper7.NativeDfsMaskedRuntime
import Paper7.NativeDfsMaskedCount
import Paper7.NativeDfsEventValidity

/-! One fixed ordinary machine generates the live frames for exactly
the typed addresses of the paper. Both the time on rejected prefixes
and the head positions during every replay round are charged. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime
open Bank Micro Hardware NativeDfsControl NativeGraphTable NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def env_ (tag:Fin E→Class ar) (d:Fin ar) (n m:ℕ):Fin 5→ℕ:=input (packets tag) (2^ar) (2^d.val) n m
def rad_ (tag:Fin E→Class ar) (d:Fin ar) (n m:ℕ):ℕ:=radix (packets tag) (2^d.val) n m
def memory (tag:Fin E→Class ar) (d:Fin ar) (n m t:ℕ):ℤ→Bool:=
  iterateRows (program.rows (env_ tag d n m)) Seed.blank t

theorem prepared (tag:Fin E→Class ar) (d:Fin ar) (n m t:ℕ):
    let q:=rad_ tag d n m;let ws:=staticWeights tag d n;let ss:=(stackStep ws)^[t] (pushRoot n m)
    memory tag d n m (t+1) (size q)=true ∧ Represents q ws ss (memory tag d n m (t+1)):=by
  let q:=rad_ tag d n m;let ws:=staticWeights tag d n
  have ok:=root_ok tag d n m
  induction t with
  | zero=>
    constructor
    · exact (row tag d n m (size q) Seed.blank le_rfl).mpr (Or.inl rfl)
    · intro a ha;change a<size (radix (packets tag) (2^d.val) n m) at ha;have spec:=row tag d n m a Seed.blank ha.le
      simpa only [Seed.blank,Bool.false_eq_true,if_false,Nat.ne_of_lt ha,false_or] using spec
  | succ t ih=>
    obtain ⟨mark,reps⟩:=ih
    let ram:=memory tag d n m (t+1);let ss:=(stackStep ws)^[t] (pushRoot n m)
    have small:Fits q ws ss:=iter_fits ok t
    have disk:readAt (size q) ram=image q ws ss:=by
      funext a;apply propext
      exact ⟨fun ⟨ha,yes⟩=>(reps a ha).mp yes,fun yes=>⟨floor_bound small yes,(reps a (floor_bound small yes)).mpr yes⟩⟩
    constructor
    · exact (row tag d n m (size q) ram le_rfl).mpr (Or.inl rfl)
    · intro a ha;have spec:=row tag d n m a ram ha.le
      change rows 0 ram (program.rows (env_ tag d n m)) a=true↔a=size q ∨
        (if ram (size q)=true then transition q (slots (packets tag) (2^d.val)*n) (readAt (size q) ram) a else _) at spec
      rw [if_pos mark,or_iff_right (Nat.ne_of_lt ha),disk,←length_static tag d n,executed small] at spec
      rw [Function.iterate_succ_apply'];exact spec

theorem eras (tag:Fin E→Class ar) (d:Fin ar) (n m j:ℕ):
    memory tag d n m (j+1) 0=true ↔ (stackStep (staticWeights tag d n))^[j] (pushRoot n m)=[]:=
  stopped (iter_fits (root_ok tag d n m) j) (prepared tag d n m j).2

def scale (tag:Fin E→Class ar) (d:Fin ar) (n m:ℕ):ℕ:=packets tag+2^ar+2^d.val+n+m

theorem complete:∃A e:ℕ,∀{E ar:ℕ} (tag:Fin E→Class ar) (d:Fin ar) (n m:ℕ),
    let ws:=staticWeights tag d n;let fee:=A*(scale tag d n m+1)^e
    ∃j≤traffic ws n m,∃t,t≤(traffic ws n m+2)*fee ∧
      Outcome program (env_ tag d n m) Seed.blank t fee (memory tag d n m (j+1)) ∧
      (stackStep ws)^[j] (pushRoot n m)=[] ∧
      ∀i≤j,Represents (rad_ tag d n m) ws ((stackStep ws)^[i] (pushRoot n m)) (memory tag d n m (i+1)):=by
  obtain ⟨A,e,physical_⟩:=uniform program
  refine ⟨A,e,?_⟩;intro E ar tag d n m
  let ws:=staticWeights tag d n
  obtain ⟨j,fee,more,finish⟩:=first_stop ws n m
  have vals (i:Fin 5):env_ tag d n m i≤scale tag d n m:=by
    unfold env_ scale
    generalize packets tag=B;generalize (2^ar:ℕ)=L;generalize (2^d.val:ℕ)=r
    fin_cases i <;>dsimp [input] <;>omega
  obtain ⟨t,time_,out⟩:=physical_ _ (scale tag d n m) vals (j+1) Seed.blank rfl
    (fun i hi=>Bool.eq_false_iff.mpr (fun yes=>more i (by omega) ((eras tag d n m i).mp yes)))
    ((eras tag d n m (j+1)).mpr finish)
  exact ⟨j+1,fee,t,time_.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right fee 2)),out,finish,fun i _=>(prepared tag d n m i).2⟩

theorem event (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ) {s:Slot} {ss:List Slot}
    (state:(stackStep (staticWeights tag d n))^[i] (pushRoot n m)=s::ss) (done_:ss.length=(staticWeights tag d n).length):
    ∃x:Original.Screened (symbols (labels tag) d) d.val n m,x.val.val=(digits ss).reverse:=by
  apply (original ..).mp;apply Seed.seen_at (staticWeights tag d n) n m i
  simp only [state,issue,done_,lt_self_iff_false,if_false,List.mem_singleton]

end Paper7.NativeDfsBudget.Masked.Runtime
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.complete
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.event
