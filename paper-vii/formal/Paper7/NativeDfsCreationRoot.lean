import Paper7.NativeDfsCreationNames

/-! Initialize the first directory from the actual graph sizes.
Original vertices have creation frame zero and their original
combined row/column identifier. The root chooses the one width
used for all later directory copies. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation.Root
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable NativeBinary NativeMoment
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionExposedPublicPowers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def env (E V H:ℕ):Fin 3→ℕ:=![E,V,H]
def vertices:Term 3:=(Term.var 1).plus (.var 2)
def bits:Term 3:=(((Term.constant 7).times vertices).plus ((Term.constant 24).times (.var 0))).plus (.constant 1)
def radix:Term 3:=(bits.plus vertices).plus (.constant 1)
def initial:Plan 3:=times vertices
  (.seq (word (.constant 0) radix.up bits.up (.constant 0)) (word (.constant 0) radix.up bits.up index))

theorem shape (E V H:ℕ):bits.eval (env E V H)=originWidth (V+H) E:=by
  change ((Term.constant 7).times vertices).eval _+((Term.constant 24).times (Term.var 0)).eval _+1=_
  rw [Term.times_value,Term.times_value];rfl

theorem listed (E V H:ℕ) (raw:List Bool):
    let v:=env E V H;let m:=rows 0 (memory raw) ((family (.constant 0) radix).rows v)
    text_ (radix.eval v) m ((top (.constant 0) radix).eval v) initial v=
      savedFile (originWidth (V+H) E) (V+H) (fun i=>(0,i)):=by
  let v:=env E V H;let U:=radix.eval v;let C:=(top (.constant 0) radix).eval v
  let m:=rows 0 (memory raw) ((family (.constant 0) radix).rows v)
  let B:=originWidth (V+H) E;let n:=V+H
  have size_:bits.eval v=B:=shape E V H
  have used:vertices.eval v=n:=rfl
  have lim:U=B+n+1:=by change bits.eval v+vertices.eval v+1=_;rw [size_,used]
  have fs:n≤B:=by dsimp only [B,n,originWidth,charge];omega
  obtain ⟨grid,_⟩:=power_grid (.constant 0) radix v (memory raw)
  change text_ U m C (times vertices _) v=_
  rw [repeat_ vertices _ _ _ _ v (by rw [used];omega),used]
  apply List.flatMap_congr;intro j hj
  have inside:j<n:=List.mem_range.mp hj
  let z:=extend v j
  have powers:Powers m 0 (radix.up.eval z) C:=by rw [Term.lifted];exact grid
  have result (p:Term 4) (small:p.eval z≤U) (finite:p.eval z<2^B):
      text_ U m C (word (.constant 0) radix.up bits.up p) z=CircuitEncoding.Code.field B (p.eval z):=by
    apply (word_ (.constant 0) radix.up bits.up p U z m C powers
      (by rw [Term.lifted,size_];omega) (by rw [Term.lifted,Term.lifted,size_];omega)
      (by rw [Term.lifted];exact small) (by rw [Term.lifted,size_];exact finite)).trans
    rw [Term.lifted,size_]
  change text_ U m C (word (.constant 0) radix.up bits.up (.constant 0)) z++
    text_ U m C (word (.constant 0) radix.up bits.up index) z=_
  rw [result (.constant 0) (Nat.zero_le _) (Nat.two_pow_pos _),
    result index (by rw [index_value];omega) (by rw [index_value];exact inside.trans (fs.trans_lt Nat.lt_two_pow_self))]
  rfl

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀(E V H:ℕ) (raw:List Bool),Fields.bits (f (RawFamily.binarySource (by decide:3≤252) (env E V H) raw))=
      savedFile (originWidth (V+H) E) (V+H) (fun i=>(0,i)):=by
  obtain ⟨D,o,f,A,e,clk,pr⟩:=physical (by decide:3≤252) (family (.constant 0) radix) initial radix (top (.constant 0) radix)
  exact ⟨D,o,f,A,e,clk,fun E V H raw=>(pr _ _ (Nat.zero_lt_succ _)).trans (listed E V H raw)⟩

end Paper7.NativeDfsNetwork.Directory.Creation.Root
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.Root.ordinary
