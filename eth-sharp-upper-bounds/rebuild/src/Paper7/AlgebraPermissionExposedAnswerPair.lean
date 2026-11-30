import Paper7.AlgebraPermissionExposedReplyPair
import Paper7.RawFamilyRAMFile

/-! The ordinary source-and-terminal-RAM file contains the entire
answer prefix. Real tape reach bounds its length, and every omitted
far cell is known to be blank. -/
namespace Paper7.PermissionExposedAnswerPair
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionExposedReplySlice

theorem read (x:Input) (m:ℤ→Bool) (T w:ℕ) (high:∀j:ℕ,T<j→m j=false) (head:Head m 0 w):
    let y:Fin (T+1)→Bool:=fun i=>m i.val
    Fields.bits (PermissionExposedReplyPair.result (pair x y))=view m (w+1) w:=by
  let y:Fin (T+1)→Bool:=fun i=>m i.val
  let f:=pair x y;let src:=x.1;let a:=src+1+src;let raw:=memory (Fields.bits f)
  have n:f.1=(src+1)+(src+(T+1)):=rfl
  have within:w≤T+1:=by
    by_contra no
    have far:=high (w-1) (by omega)
    have old:=head.1 (w-1) (by omega)
    rw [Nat.zero_add,far] at old;contradiction
  have h₀:Head raw 0 src:=⟨fun i hi=>by rw [Nat.zero_add];exact NativeBoolean.BinaryCode.pair_prefix x y i hi,
    by rw [Nat.zero_add];exact NativeBoolean.BinaryCode.pair_boundary x y⟩
  have cell (z:ℕ):raw (a+z:ℕ)=m z:=RawFamily.pair_ram x T m high z
  have h₁:Head raw a w:=⟨fun i hi=>(cell i).trans (by simpa only [Nat.zero_add] using head.1 i hi),
    (cell w).trans (by simpa only [Nat.zero_add] using head.2)⟩
  have cut:=PermissionExposedReplyPair.evaluated f src w (by omega) (by omega) h₀ h₁
  dsimp only;apply cut.trans
  rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
  change raw (a+w+1+i.val:ℕ)=m (w+1+i.val:ℕ)
  rw [show a+w+1+i.val=a+(w+1+i.val) by omega];exact cell _

#print axioms read
end Paper7.PermissionExposedAnswerPair
