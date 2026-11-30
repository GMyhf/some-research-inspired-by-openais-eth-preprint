import Paper7.QuadraticVerifierPhysicalPolicyKernel
import Paper7.QuadraticVerifierPhysicalPolicyOrder

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

def part (j : Term k) (keep value : Formula k):Formula k:=whenEq j (.constant 0) keep value
def symbols (G B S src f h a r j k' : Term k):Formula k:=
  let i:=r.minus (.constant 1)
  let raw:=whenLT j S (part k' (.fixed true) (.bit (src.plus j))) (.fixed false)
  let mark:=binary (· && ·) (.bit (f.plus i)) (.bit (numbered h G i i))
  let code:=whenLT j B (part k' mark (.bit (numbered a B i j))) (.fixed false)
  whenEq r (.constant 0) raw code

def cells (xs : List Bool) (cut : Fin g→Bool) (B : ℕ) (r j k : ℕ):Bool:=
  if r=0 then if j<xs.length then if k=0 then true else byte xs j else false
  else if j<B then if k=0 then fbit cut (r-1) else byte (Code.field B (r-1)) j else false

theorem ltCases (a b : Term k) (L R : Formula k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst : ℕ) (val : Bool)
    (yes:a.eval v<b.eval v→L.Yields v m dst val) (no:¬a.eval v<b.eval v→R.Yields v m dst val):
    (whenLT a b L R).Yields v m dst val:=by
  apply branch_yields
  · intro eq;change a.eval v+1-b.eval v=0 at eq;exact yes (by omega)
  · intro eq;change a.eval v+1-b.eval v≠0 at eq;exact no (by omega)

theorem cell_value (G B S src F H A r j k' : Term d) (v : Fin d→ℕ) (m : ℤ→Bool)
    (p : Program (Gate (Fin w)) g) (xs : List Bool) (dst : ℕ)
    (size:G.eval v=g) (len:S.eval v=xs.length) (rt:r.eval v<g+1)
    (srcSafe:src.eval v+xs.length≤dst) (flagSafe:F.eval v+g≤dst) (demandSafe:H.eval v+g*g≤dst) (numsSafe:A.eval v+g*B.eval v≤dst)
    (data_:NativeBinary.view m (src.eval v) xs.length=xs) (ready:Prepared p m (B.eval v) (F.eval v) (H.eval v) (A.eval v)):
    (symbols G B S src F H A r j k').Yields v m dst (cells xs (SelectedPolicy.cut p) (B.eval v) (r.eval v) (j.eval v) (k'.eval v)):=by
  apply branch_yields
  · intro eq;change r.eval v=0 at eq;rw [cells,if_pos eq];apply ltCases
    · intro small;rw [len] at small;rw [if_pos small]
      apply branch_yields
      · intro z;change k'.eval v=0 at z;rw [if_pos z];exact fixed_yields ..
      · intro nz;change k'.eval v≠0 at nz;rw [if_neg nz]
        exact bit_yields _ _ _ (by change src.eval v+j.eval v<dst;omega) (byte_view _ _ _ _ data_ (j.eval v) small)
    · intro large;rw [len] at large;rw [if_neg large];exact fixed_yields ..
  · intro nz;change r.eval v≠0 at nz;rw [cells,if_neg nz];apply ltCases
    · intro small;rw [if_pos small];let i:=r.eval v-1;have fit:i<g:=by unfold i;omega
      let I:Fin g:=⟨i,fit⟩;let key:=r.minus (.constant 1)
      have idx:key.eval v=i:=rfl
      apply branch_yields
      · intro eq;change k'.eval v=0 at eq;rw [if_pos eq]
        have flag_:=bit_yields (F.plus key) v m (dst:=dst) (b:=m (F.eval v+i:ℕ)) (by change F.eval v+i<dst;omega) rfl
        have q:=within (H.eval v) g g i i fit fit
        have at_:(numbered H G key key).eval v=H.eval v+i*g+i:=by rw [numbered_value,size,idx]
        have mask:=bit_yields (numbered H G key key) v m (dst:=dst) (b:=m (H.eval v+i*g+i:ℕ)) (by rw [at_];omega) (congrArg m (congrArg Nat.cast at_))
        have together:=binary_results (· && ·) _ _ flag_ mask
        refine ⟨together.1,together.2.trans ?_⟩
        exact (ready.decisions I).trans (by change SelectedPolicy.cut p I=fbit (SelectedPolicy.cut p) i;rw [fbit,dif_pos fit])
      · intro ne;change k'.eval v≠0 at ne;rw [if_neg ne]
        have safe:=within (A.eval v) g (B.eval v) i (j.eval v) fit small
        have at_:(numbered A B key j).eval v=A.eval v+i*B.eval v+j.eval v:=by rw [numbered_value,idx]
        exact bit_yields _ _ _ (by rw [at_];omega) (by rw [at_];exact ready.numerals i fit (j.eval v) small)
    · intro large;rw [if_neg large];exact fixed_yields ..

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy.cell_value

