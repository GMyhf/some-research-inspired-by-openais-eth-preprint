import Paper7.NativeDfsOriginPointer
import Paper7.NativePhysicalMeasuredDimensions

/-! Produce all canonical creation addresses from the previous
directory and the newly emitted links. The dimensions charge the
actual signed graph rows, complete pointer fields and copied pairs. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation
open NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable NativeBinary NativeMoment
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat PermissionExposedPublicPowers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages CircuitEncoding.Code

abbrev Origin:=ℕ×ℕ
abbrev Ref:=Bool×ℕ
def rowsOf (W N:ℕ) (r:ℕ→Ref):List Bool:=blocks N (fun i=>reference (r i).1 W (r i).2)
def savedFile (B N:ℕ) (p:ℕ→Origin):List Bool:=blocks N (fun i=>pair B (p i).1 (p i).2)
def resolve (depth:ℕ) (p:ℕ→Origin) (r:Ref):Origin:=if r.1 then (depth,r.2) else p r.2
def dims (W N P B depth:ℕ):Fin 5→ℕ:=![W,N,P,B,depth]
def afterDir:Term 5:=((Term.var 0).plus (.constant 1)).times (.var 1)
def afterBoth:Term 5:=afterDir.plus ((saved (.var 3)).times (.var 2))
def bound:Term 5:=((((afterBoth.plus (.var 0)).plus (.var 1)).plus (saved (.var 3))).plus (.var 4)).plus (.constant 1)
def template:Plan 5:=times (.var 1)
  (cell afterBoth.up bound.up (Term.var (k:=5) 3).up (Term.var (k:=5) 4).up afterDir.up (.constant 0) (Term.var (k:=5) 0).up index)
def input (W N P B:ℕ) (r:ℕ→Ref) (p:ℕ→Origin):List Bool:=rowsOf W N r++savedFile B P p

theorem pair_length (B d i:ℕ):(pair B d i).length=2*B:=by rw [pair,List.length_append,field_length,field_length];omega
theorem named_length (W N:ℕ) (r:ℕ→Ref):(rowsOf W N r).length=(W+1)*N:=by
  rw [rowsOf,blocks_length _ _ _ (fun _=>ref_length ..),Nat.mul_comm]
theorem saved_length (B P:ℕ) (p:ℕ→Origin):(savedFile B P p).length=2*B*P:=by
  rw [savedFile,blocks_length _ _ _ (fun _=>pair_length ..),Nat.mul_comm]

set_option maxHeartbeats 500000 in
theorem output (W N P B depth:ℕ) (r:ℕ→Ref) (p:ℕ→Origin)
    (valid:∀i<N,(r i).2<W ∧ (r i).2<2^B ∧ ((r i).1=false→(r i).2<P))
    (live:depth<2^B):
    let v:=dims W N P B depth;let m:=rows 0 (memory (input W N P B r p)) ((family afterBoth bound).rows v)
    text_ (bound.eval v) m ((top afterBoth bound).eval v) template v=savedFile B N (fun i=>resolve depth p (r i)):=by
  let v:=dims W N P B depth;let xs:=input W N P B r p
  let m:=rows 0 (memory xs) ((family afterBoth bound).rows v)
  let C:=(top afterBoth bound).eval v;let U:=bound.eval v
  have dir_:afterDir.eval v=(W+1)*N:=by rw [afterDir,Term.times_value];rfl
  have B_:(saved (Term.var (k:=5) 3)).eval v=2*B:=by change B+B=2*B;omega
  have both:afterBoth.eval v=(W+1)*N+2*B*P:=by change afterDir.eval v+((saved _).times _).eval _=_;rw [Term.times_value,dir_,B_];rfl
  have ub:U=afterBoth.eval v+W+N+2*B+depth+1:=by change afterBoth.eval v+W+N+(B+B)+depth+1=_;omega
  have total:xs.length=afterBoth.eval v:=by rw [both];change (rowsOf W N r++savedFile B P p).length=_;rw [List.length_append,named_length,saved_length]
  obtain ⟨grid,keep⟩:=power_grid afterBoth bound v (memory xs)
  have cap:afterBoth.eval v≤C:=by change afterBoth.eval v≤afterBoth.eval v+_;exact Nat.le_add_right ..
  have all_:view m 0 xs.length=xs:=(below_view (memory xs) m (afterBoth.eval v) 0 xs.length keep (by omega)).trans (memory_view xs)
  obtain ⟨main,parents⟩:=view_split m 0 (rowsOf W N r) (savedFile B P p) all_
  rw [Nat.zero_add,named_length] at parents
  have one (i:ℕ) (hi:i<N):
      text_ U m C (cell afterBoth.up bound.up (Term.var (k:=5) 3).up (Term.var (k:=5) 4).up afterDir.up (.constant 0) (Term.var (k:=5) 0).up index) (extend v i)=
        pair B (resolve depth p (r i)).1 (resolve depth p (r i)).2:=by
    let z:=extend v i;let wid:Term 6:=(Term.var (k:=5) 0).up;let a:=startAt (.constant 0) wid index
    have addr:a.eval z=(W+1)*i:=by change 0+(index.times (wid.plus (.constant 1))).eval z=_;rw [Term.times_value,index_value];change 0+i*(W+1)=_;rw [Nat.zero_add,Nat.mul_comm]
    have row_:view m ((W+1)*i) (W+1)=reference (r i).1 W (r i).2:=by
      simpa only [Nat.zero_add] using blocks_field (W+1) N 0 i (fun q=>reference (r q).1 W (r q).2) (fun _=>ref_length ..) m hi main
    have rights:=valid i hi
    have currentBound:(W+1)*i+(W+1)≤(W+1)*N:=(Nat.mul_succ (W+1) i).symm.le.trans (Nat.mul_le_mul_left _ hi)
    let old:=pair B (p (r i).2).1 (p (r i).2).2
    have buf (no:(r i).1=false):(W+1)*N+(r i).2*(2*B)+2*B≤C ∧ view m ((W+1)*N+(r i).2*(2*B)) (2*B)=old:=by
      have below:=(rights.2.2 no)
      have enough:(r i).2*(2*B)+2*B≤2*B*P:=by rw [Nat.mul_comm (r i).2,←Nat.mul_succ];exact Nat.mul_le_mul_left _ below
      refine ⟨by omega,?_⟩
      rw [Nat.mul_comm (r i).2];exact blocks_field (2*B) P ((W+1)*N) (r i).2 (fun j=>pair B (p j).1 (p j).2) (fun _=>pair_length ..) m below parents
    have result:=one_row afterBoth.up bound.up (Term.var (k:=5) 3).up (Term.var (k:=5) 4).up afterDir.up (.constant 0) wid index z m C
      (r i).1 (r i).2 old (by simpa only [z,Term.lifted] using grid)
      (by change W≤U;omega) rights.1 (by change view m (a.eval z) (W+1)=_;rw [addr];exact row_)
      (by change a.eval z+W+1≤C;rw [addr];omega) (by change 2*B≤U;omega) (by change depth≤U;omega) live rights.2.1
      (by rw [Term.lifted,dir_];exact buf)
    apply result.trans;unfold resolve;cases h:(r i).1 <;>rfl
  change text_ U m C template v=_
  rw [show template=times (.var 1) _ from rfl,repeat_ _ _ _ _ _ _ (by change N≤U;omega)]
  apply List.flatMap_congr;intro i hi;exact one i (List.mem_range.mp hi)

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀(W N P B depth:ℕ) (r:ℕ→Ref) (p:ℕ→Origin),
    (∀i<N,(r i).2<W ∧ (r i).2<2^B ∧ ((r i).1=false→(r i).2<P))→depth<2^B→
    Fields.bits (f (RawFamily.binarySource (by decide:5≤252) (dims W N P B depth) (input W N P B r p)))=
      savedFile B N (fun i=>resolve depth p (r i)):=by
  obtain ⟨D,o,f,A,e,clk,print⟩:=physical (by decide:5≤252) (family afterBoth bound) template bound (top afterBoth bound)
  refine ⟨D,o,f,A,e,clk,?_⟩;intro W N P B depth r p valid live
  exact (print _ _ (Nat.zero_lt_succ _)).trans (output W N P B depth r p valid live)

end Paper7.NativeDfsNetwork.Directory.Creation
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.ordinary
