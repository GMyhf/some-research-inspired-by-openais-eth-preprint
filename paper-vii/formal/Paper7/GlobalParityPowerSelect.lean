import Paper7.GlobalParityPowerBuffers

/-! Initialize the true field unit and select between two complete field
words using one physical source bit. Both operations preserve all
earlier source, coefficient and operand cells. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure GlobalParityFieldMachine
open PermissionModulusPredicate PermissionModulusTest QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
def firstP:Test (k+1):=.branch PermissionModulusTest.index (.constant 0) (.fixed true) (.fixed false)
def startUnit (M d:Term k):Family k:=writeAll M d firstP
theorem seeded (i:ℕ) (M d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i):
    let out:=rows 0 m ((startUnit M d).rows v)
    agree (d.eval v) out m ∧ Holds i (d.eval v) out 1:=by
  have one:=written M d firstP v m (fun j=>decide (j=0)) (by
    intro j _;simp only [firstP,PermissionModulusTest.Correct,Test.safe,Test.value,idx,Term.eval];by_cases z:j=0 <;>simp [z])
  refine ⟨one.1,?_⟩
  unfold Holds inputWord;rw [view_ofFn];apply congrArg List.ofFn;funext j
  exact (one.2 j.val (size.symm ▸ j.isLt)).trans (unit_bit i j).symm
def selectP (flag A D:Term k):Test (k+1):=
  let f:Test (k+1):=.word flag.up
  .binary (·||·) (.binary (·&&·) f (digits A.up PermissionModulusTest.index))
    (.binary (fun b x=>(!b)&&x) f (digits D.up PermissionModulusTest.index))
def selectWord (M flag A D dest:Term k):Family k:=writeAll M dest (selectP flag A D)
theorem selected (i:ℕ) (M flag A D dest:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i)
    (x y:(tower i).K) (b:Bool) (flagBound:flag.eval v<dest.eval v) (flagBit:m (flag.eval v)=b)
    (hx:Holds i (A.eval v) m x) (hy:Holds i (D.eval v) m y)
    (lx:A.eval v+width i≤dest.eval v) (ly:D.eval v+width i≤dest.eval v):
    let out:=rows 0 m ((selectWord M flag A D dest).rows v)
    agree (dest.eval v) out m ∧ Holds i (dest.eval v) out (if b then x else y):=by
  let choose:=fun j:ℕ=>if b then m (A.eval v+j:ℕ) else m (D.eval v+j:ℕ)
  have one:=written M dest (selectP flag A D) v m choose (by
    intro j hj;rw [size] at hj
    simp only [PermissionModulusTest.Correct,selectP,digits,Test.safe,Test.value,Term.plus,Term.eval,Bin.eval,Term.lifted,idx]
    refine ⟨⟨⟨flagBound,by omega⟩,⟨flagBound,by omega⟩⟩,?_⟩
    rw [flagBit];cases b <;>simp [choose])
  refine ⟨one.1,?_⟩
  unfold Holds inputWord;rw [view_ofFn];apply congrArg List.ofFn;funext j
  unfold selectWord;rw [one.2 j.val (size.symm ▸ j.isLt)]
  cases b with
  | false=>exact view_field m _ _ _ hy j
  | true=>exact view_field m _ _ _ hx j
#print axioms selected
end Paper7.GlobalParityFieldArithmetic
end
