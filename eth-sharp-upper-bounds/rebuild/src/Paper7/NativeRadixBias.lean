import Paper7.NativeRadixWord
import Paper7.NativeFixedBlocks
import Paper7.NativePublicBinaryField

namespace Paper7.NativeSignedRadix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation FinitePrecision

def powerWord (k d:Term h):Family h:=ResidueSlices.paint (k.plus (.constant 1)) d
  (.branch (ResidueSlices.index h) k.up (.fixed true) (.fixed false))

theorem power_written (k d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((powerWord k d).rows v)
    view out (d.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) (2^k.eval v) [] ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let f:Formula (h+1):=.branch (ResidueSlices.index h) k.up (.fixed true) (.fixed false)
  have safe:∀j<(k.plus (.constant 1)).eval v,f.safe (extend v j) (d.eval v):=by
    intro j _
    simp only [f,Formula.safe,Formula.tree]
    split_ifs <;> trivial
  have written:=ResidueSlices.painted (k.plus (.constant 1)) d f v m safe
  refine ⟨(low_at ..).mpr ?_,written.2⟩
  intro i
  apply (written.1 i).trans
  simp only [f,UniformTableau.branch_value,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  change (if i.val=k.eval v then true else false)=(2^k.eval v).testBit i.val
  rw [Nat.testBit_two_pow]
  by_cases eq_:i.val=k.eval v <;> simp [eq_,eq_comm]

def biasBody (k d:Term h):Family (h+1):=
  powerWord k.up (d.up.plus ((k.up.plus (.constant 1)).times (ResidueSlices.index h)))
def biasFamily (k N d:Term h):Family h:=.each N (biasBody k d)
def biasSteps (k d:Term h) (v:Fin h→ℕ) (N:ℕ):List Row:=
  (List.range N).flatMap (fun i=>(biasBody k d).rows (extend v i))

theorem bias_steps (k d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ):
    let out:=rows 0 m (biasSteps k d v N)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧
      ∀j,j<N → view out (d.eval v+(k.eval v+1)*j) (k.eval v+1)=BitStream.low (k.eval v+1) (2^k.eval v) []:=by
  induction N with
  | zero=>exact ⟨fun _ _=>rfl,by intro j hj;omega⟩
  | succ N ih=>
    let now:=rows 0 m (biasSteps k d v N)
    have one:=power_written k.up (d.up.plus ((k.up.plus (.constant 1)).times (ResidueSlices.index h))) (extend v N) now
    simp only [Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last] at one
    simp only [biasSteps,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(one.2 j (by omega)).trans (ih.1 j hj),?_⟩
    intro j hj
    by_cases same:j=N
    · subst j;exact one.1
    · have small:j<N:=by omega
      have fit:d.eval v+(k.eval v+1)*j+(k.eval v+1)≤d.eval v+(k.eval v+1)*N:=by
        have t:=Nat.mul_le_mul_left (k.eval v+1) small
        rw [Nat.mul_succ] at t
        omega
      exact (below_view now _ _ _ _ one.2 fit).trans (ih.2 j small)

theorem constant_blocks (b N x:ℕ):
    NativeMoment.blocks N (fun _=>BitStream.low b x [])=
      (List.replicate N x).flatMap (fun x=>BitStream.low b x []):=by
  induction N with
  | zero=>rfl
  | succ N ih=>
    simp only [NativeMoment.blocks,List.range_succ,List.flatMap_append,List.flatMap_singleton,
      List.replicate_succ']
    exact congrArg (·++BitStream.low b x []) ih

theorem bias_written (k N d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((biasFamily k N d).rows v)
    view out (d.eval v) ((k.eval v+1)*N.eval v)=
      encode ((k.eval v+1)*N.eval v) (bias (k.eval v) (N.eval v):Word ((k.eval v+1)*N.eval v)) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  have h:=bias_steps k d v m (N.eval v)
  refine ⟨?_,h.1⟩
  have full_:=NativeFixedBlocks.collected (k.eval v+1) (N.eval v) (d.eval v)
    (fun _=>BitStream.low (k.eval v+1) (2^k.eval v) []) _ h.2
  rw [Nat.mul_comm (N.eval v) (k.eval v+1)] at full_
  exact full_.trans ((constant_blocks _ _ _).trans (bias_word (k.eval v) (N.eval v)).symm)

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.bias_written
