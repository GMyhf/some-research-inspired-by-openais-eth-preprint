import Paper7.GlobalParityFieldProduct

/-! Produce and use the entire public tower multiplication table on the
same tape as the two original operands. The selected output file is
their actual product word, in the trace-one tower's original basis. -/
noncomputable section
namespace Paper7.GlobalParityFieldArithmetic
open GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure GlobalParityFieldMachine
open PermissionExposedGrid4 QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def afterTable (B M:Term k):Term k:=B.plus ((M.plus (.constant 1)).times (cubed M))
theorem room (B M:Term k) (v:Fin k→ℕ):(afterTable B M).eval v=GlobalParityPhysicalPlane.cost (geometry B M) v:=by
  simp [afterTable,cubed,Term.times_value,Term.plus,Term.eval,Bin.eval,GlobalParityPhysicalPlane.cost,geometry]
theorem known (i:ℕ) (B M:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (size:M.eval v=width i):
    let T:=width i;let K:=(afterTable B M).eval v;let out:=rows 0 m ((circuit B M).rows v)
    (∀j:ℕ,j<B.eval v→ out j=m j) ∧ ∀a b c:Fin T,
      index (B.eval v) T T T T a b c<K ∧ out (index (B.eval v) T T T T a b c:ℕ)=bit (triple (tower i) a b c):=by
  let T:=width i
  have limit_:(afterTable B M).eval v=B.eval v+(T+1)*(T*(T*T)):=by rw [room];simp [GlobalParityPhysicalPlane.cost,geometry,Term.plus,Term.eval,Bin.eval,size,T]
  have Broom:B.eval v≤(afterTable B M).eval v:=by rw [limit_];omega
  constructor
  · intro j hj
    have h:=constructed B M v m j ((room B M v) ▸ (hj.trans_le Broom))
    exact h.trans ((before m (B.eval v) (M.eval v) j hj).symm)
  · intro a b c
    have inner:=last_bound T a b c a.isLt b.isLt c.isLt
    constructor
    · change index (B.eval v) T T T T a b c<(afterTable B M).eval v
      rw [limit_,Nat.succ_mul];unfold index;omega
    · have h:=output i B M v m size a b c
      rw [raw_] at h
      have eq:index (B.eval v) T T T T a b c=B.eval v+T*(T*(T*T))+place T a b c:=by unfold index place;ring
      change rows 0 m ((circuit B M).rows v) (index (B.eval v) T T T T a b c:ℕ)=_;rw [eq];exact h
def program (M:Term k):Family k:=
  let B:=M.plus M
  .seq (circuit B M) (multiply B M (.constant 0) M (afterTable B M))
theorem all_ (i:ℕ) (M:Term k) (v:Fin k→ℕ) (size:M.eval v=width i) (x y:(tower i).K):
    let m:=memory (inputWord i x++inputWord i y);let d:=(afterTable (M.plus M) M).eval v
    view (rows 0 m ((program M).rows v)) d (width i)=inputWord i (x*y):=by
  let m:=memory (inputWord i x++inputWord i y);let B:=M.plus M;let d:=afterTable B M
  let out:=rows 0 m ((circuit B M).rows v)
  have T:=known i B M v m size
  have bl:B.eval v=width i+width i:=by change M.eval v+M.eval v=_;rw [size]
  have ge:B.eval v≤d.eval v:=by rw [room];change B.eval v≤B.eval v+_;omega
  have lx:(inputWord i x).length=width i:=List.length_ofFn
  have ly:(inputWord i y).length=width i:=List.length_ofFn
  obtain ⟨l0,l1⟩:=view_split m 0 (inputWord i x) (inputWord i y) (memory_view _)
  rw [lx] at l0 l1;rw [ly,Nat.zero_add] at l1
  have sm:=multiplied i B M (.constant 0) M d v out size x y (by
    intro a;change 0+a.val<d.eval v ∧ out (0+a.val:ℕ)=_;have h:0+a.val<B.eval v:=by rw [bl];omega
    exact ⟨h.trans_le ge,(T.1 _ h).trans (view_field m 0 _ _ l0 a)⟩) (by
    intro a;rw [size];have h:width i+a.val<B.eval v:=by rw [bl];omega
    exact ⟨h.trans_le ge,(T.1 _ h).trans (view_field m (width i) _ _ l1 a)⟩) T.2
  simp only [program,Family.rows,rows_append];exact sm.2
theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun L=>C*(L+1)^e) ∧
    ∀i:ℕ,∀x y:(tower i).K,Fields.bits (f (RawFamily.binarySource (by decide:1≤252) ![width i] (inputWord i x++inputWord i y)))=inputWord i (x*y):=by
  let M:Term 1:=.var 0
  obtain ⟨D,o,f,C,e,p,out⟩:=PermissionExposedSliceFile.ordinary (program M) (by decide) (afterTable (M.plus M) M) M
  exact ⟨D,o,f,C,e,p,fun i x y=>(out ![width i] _).trans (all_ i M ![width i] rfl x y)⟩
#print axioms ordinary
end Paper7.GlobalParityFieldArithmetic
end
