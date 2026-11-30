import Paper7.MainUniformWalkMachine
import Paper7.FinitePrecisionPhysicalSigned

/-! Physical source-to-matrix entry. The factorial weights and the
final full exchange use the original walk. The Taylor precision is
computed from the node count itself. -/
noncomputable section
namespace Paper7.MainUniform.Walk
open Scope NativeDfsControl NativeDfsControl.Files Numbers MainLayout PhysicalChart

def precision (q:ℕ):ℕ:=shiftedBits q+2
theorem precision_pos (q:ℕ):0<precision q:=Nat.succ_pos _
theorem precision_room (q:ℕ):q+1<2^precision q:=by
  have h:q+1≤precision q:=by unfold precision shiftedBits rowBits;nlinarith
  exact h.trans_lt Nat.lt_two_pow_self
theorem precision_ {α:Type} (s:α→Word) (q:α→ℕ) (count:N s q):N s (fun x=>precision (q x)):=by
  let n:=fun x=>q x+1
  let z:=fun x=>tally (n x)
  have num:N s n:=plus count (const s 1)
  have b:=num.then_ (NativePublicNumbers.logarithm_from z n (fun _=>Nat.succ_pos _) (copy z)).computes
  exact plus (plus (mul (plus (const s 3) b) (plus (mul (const s 4) count) (const s 3))) (mul (plus (const s 1) b) count)) (const s 2)

theorem matrix {α:Type} (s:α→Word) (C:α→Scope.Input) (lo k w:α→ℕ)
    (u y:(x:α)→L (C x).toSource) (raw:Computes s (fun x=>(C x).file)) (base_:N s lo) (degree:N s k)
    (width:N s w) (first:N s (fun x=>((C x).code (u x)).val)) (last:N s (fun x=>((C x).code (y x)).val))
    (bits:∀x,0<w x) (room:∀x,lo x+k x+1<2^w x):Words.Out s w (fun x=>intMatrix (lo x) (k x) (u x) (y x)):=by
  let p:=fun x=>(⟨C x,lo x,k x,w x,(C x).code (y x),bits x,room x⟩:Machine.Query)
  have params:Computes s (fun x=>tuple (p x).params):=base_.both (degree.both (width.both (last.both (constant s []).computes)))
  have input:Computes s (Machine.Query.file∘p):=raw.both params
  have banks:=input.then_ (Machine.compiled.reindex p)
  let idx:=fun x=>(C x).code (full (u x))
  have at_:=swapped s C raw u first
  have accumulated:=Words.read s w (fun x=>(C x).Size) (fun x=>summed (C x) (lo x) (k x) ((C x).code (y x))) idx width at_ banks
  apply (signed s w lo _ width base_ accumulated).congr;intro x
  simp only [idx,summed,column,Equiv.symm_apply_apply,WalkEmitter.weight,intMatrix]

theorem original {α:Type} (s:α→Word) (C:α→Scope.Input) (lo k:α→ℕ)
    (u y:(x:α)→L (C x).toSource) (raw:Computes s (fun x=>(C x).file)) (base_:N s lo) (degree:N s k)
    (first:N s (fun x=>((C x).code (u x)).val)) (last:N s (fun x=>((C x).code (y x)).val))
    (interval:∀x,lo x+k x≤(C x).Q):Words.Out s (fun x=>precision (C x).Q) (fun x=>intMatrix (lo x) (k x) (u x) (y x)):=
  matrix s C lo k _ u y raw base_ degree (precision_ s _ (Scope.Input.arg s C raw 3)) first last
    (fun _=>precision_pos _) (fun x=>(Nat.succ_le_succ (interval x)).trans_lt (precision_room _))

end Paper7.MainUniform.Walk
#print axioms Paper7.MainUniform.Walk.matrix
#print axioms Paper7.MainUniform.Walk.original
