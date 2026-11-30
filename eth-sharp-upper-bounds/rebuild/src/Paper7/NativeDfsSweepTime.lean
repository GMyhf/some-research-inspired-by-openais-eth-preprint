import Paper7.NativeDfsEmittingSweep

/-! The all-address writer and the legal-frame traversal are the
same fixed physical replay program, including charged writes at
nonterminal frames and all actual heads at all intermediate times. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime
open Bank Hardware NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem stop_flag (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ):
    store tag d n m (i+1) 0=true↔(stackStep (staticWeights tag d n))^[i] (pushRoot n m)=[]:=by
  have eq:=same tag d n m (i+1) 0 (Nat.zero_le _)
  change store tag d n m (i+1) 0=memory tag d n m (i+1) 0 at eq
  rw [eq];exact eras .. 

theorem finished:∃A e:ℕ,∀{E ar:ℕ} (tag:Fin E→Class ar) (d:Fin ar) (n m:ℕ),
    let ws:=staticWeights tag d n;let fee:=A*(scale tag d n m+1)^e
    ∃j≤traffic ws n m,∃t,t≤(traffic ws n m+2)*fee ∧
      Outcome sweep (env_ tag d n m) Seed.blank t fee (store tag d n m (j+1)) ∧
      (stackStep ws)^[j] (pushRoot n m)=[] ∧
      ∀i≤j,Represents (rad_ tag d n m) ws ((stackStep ws)^[i] (pushRoot n m)) (store tag d n m (i+1)):=by
  obtain ⟨A,e,machine⟩:=uniform sweep
  refine ⟨A,e,?_⟩;intro E ar tag d n m;let ws:=staticWeights tag d n
  obtain ⟨j,fee,more,finish⟩:=first_stop ws n m
  have vals (i:Fin 5):env_ tag d n m i≤scale tag d n m:=by
    unfold env_ scale;generalize packets tag=B;generalize (2^ar:ℕ)=L;generalize (2^d.val:ℕ)=r
    fin_cases i <;>dsimp [input] <;>omega
  obtain ⟨t,time_,out⟩:=machine _ (scale tag d n m) vals (j+1) Seed.blank rfl
    (fun i hi=>Bool.eq_false_iff.mpr (fun yes=>more i (by omega) ((stop_flag tag d n m i).mp yes)))
    ((stop_flag tag d n m (j+1)).mpr finish)
  refine ⟨j+1,fee,t,time_.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right fee 2)),out,finish,?_⟩
  intro i _ k small;rw [same tag d n m (i+1) k small.le];exact (prepared tag d n m i).2 k small

theorem terminal (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ):
    let v:=env_ tag d n m;let ws:=staticWeights tag d n
    store tag d n m (i+1) ((Micro.one D).eval v)=true↔
      ∃t ss,(stackStep ws)^[i] (pushRoot n m)=t::ss ∧ ss.length=ws.length:=by
  let ws:=staticWeights tag d n;let q:=rad_ tag d n m;let st:=(stackStep ws)^[i] (pushRoot n m)
  have v_: (Micro.one D).eval (env_ tag d n m)=ws.length+1:=by
    change D.eval (env_ tag d n m)+1=ws.length+1
    exact congrArg (·+1) ((D_eq ..).trans (length_static tag d n).symm)
  have fits:Fits q ws st:=iter_fits (root_ok tag d n m) i
  have lo:ws.length+1<q:=fits.1
  have base_:q≤size q:=(Nat.le_add_right q _).trans (Nat.le_add_right (base q) _)
  have valid:=height fits lo
  have true_:store tag d n m (i+1) (ws.length+1:ℕ)=true↔ws.length+1=st.length:=by
    rw [same tag d n m (i+1) (ws.length+1) (lo.le.trans base_)]
    exact ((prepared tag d n m i).2 _ (lo.trans_le base_)).trans valid
  change _↔∃t ss,st=t::ss ∧ ss.length=ws.length
  rw [v_,true_];cases st with
  | nil=>simp
  | cons t ss=>
    simp only [List.length_cons,Nat.add_left_inj]
    exact ⟨fun h=>⟨t,ss,rfl,h.symm⟩,fun ⟨_,_,e,l⟩=>(List.cons.inj e).2 ▸ l.symm⟩
end Paper7.NativeDfsBudget.Masked.Runtime
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.finished
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.terminal
