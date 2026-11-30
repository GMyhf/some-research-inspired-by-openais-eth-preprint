import Paper7.NativeDfsOriginScaling
import Paper7.AlgebraPermissionExposedSignedDigits
import Paper7.AlgebraPermissionGaussianNegate

/-! Read a packed signed row at its emitted width. Every output bit
copies a low source bit or the actual source sign, and both integers
use the same denominator sign when they are normalized. -/
noncomputable section
namespace Paper7.NativeDfsOrigin.Signed
open NativeBinary FinitePrecision PermissionDivisionSign WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def atBit (a last i:Term h):Term h:=a.plus (i.minus (i.minus last))
def index (h:ℕ):Term (h+1):=.var (Fin.last h)
def wide (a last w d:Term h):Family h:=
  let src:=atBit a.up last.up (index h)
  mapTemplate w src src d (fun x _=>x)

theorem address (a last i:Term h) (v:Fin h→ℕ):(atBit a last i).eval v=a.eval v+min (i.eval v) (last.eval v):=by
  change a.eval v+(i.eval v-(i.eval v-last.eval v))=_;omega

theorem expanded (a last w d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℤ)
    (bound:z.natAbs<2^(last.eval v)) (room:a.eval v+(last.eval v+1)≤d.eval v)
    (src:view m (a.eval v) (last.eval v+1)=encode _ (z:Word (last.eval v+1))):
    let out:=rows 0 m ((wide a last w d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧ view out (d.eval v) (w.eval v)=encode _ (z:Word (w.eval v)):=by
  let A:=a.eval v;let K:=last.eval v;let W:=w.eval v;let D:=d.eval v
  let addr:=fun i:ℕ=>A+min i K
  have pos (i:ℕ):addr i<D:=by have:=Nat.min_le_right i K;dsimp [addr];omega
  have idx (i:ℕ):(atBit a.up last.up (index h)).eval (extend v i)=addr i:=by
    rw [address,Term.lifted,Term.lifted];simp only [index,Term.eval,extend,Fin.lastCases_last,addr,A,K]
  simp only [wide,map_template,idx]
  refine ⟨fun i hi=>map_old _ _ _ _ _ _ i hi,?_⟩
  rw [map_disjoint _ _ _ _ _ _ (fun i _=>Or.inl (pos i)) (fun i _=>Or.inl (pos i)),encode,low_digits]
  apply congrArg List.ofFn;funext j
  let k:Fin (K+1):=⟨min j.val K,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩
  have got: m (addr j:ℕ)=(z:Word (K+1)).val.testBit k.val:=(low_at ..).mp src k
  rw [got,PermissionExposedSignedDigits.extension z K _ j.val bound j.isLt]
  by_cases small:j.val<K+1
  · simp only [if_pos small,k,Nat.min_eq_left (Nat.le_of_lt_succ small)]
  · simp only [if_neg small,k,Nat.min_eq_right (by omega:K≤j.val)]

def after (w d:Term h):Term h:=d.plus w
def result (w d:Term h):Term h:=PermissionGaussianNegate.oT w (after w d)
def normalize (a last flag w d:Term h):Family h:=
  .seq (wide a last w d) (PermissionGaussianNegate.emit w d flag (after w d))

theorem result_at (w d:Term h) (v:Fin h→ℕ):(result w d).eval v=PermissionGaussianNegate.out (w.eval v) ((after w d).eval v):=by
  simp only [result,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,Term.plus,Term.times_value,Term.eval,Bin.eval,
    PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]

theorem result_later (w d:Term h) (v:Fin h→ℕ):d.eval v≤(result w d).eval v:=by
  rw [result_at];change d.eval v≤PermissionGaussianNegate.out (w.eval v) (d.eval v+w.eval v)
  unfold PermissionGaussianNegate.out PermissionGaussianNegate.mux PermissionGaussianNegate.scratch;omega

theorem normalized (a last flag w d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℤ)
    (bound:z.natAbs<2^(last.eval v)) (room:a.eval v+(last.eval v+1)≤d.eval v) (fg:flag.eval v<d.eval v)
    (src:view m (a.eval v) (last.eval v+1)=encode _ (z:Word (last.eval v+1))):
    let out:=rows 0 m ((normalize a last flag w d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧
      view out ((result w d).eval v) (w.eval v)=encode _ (if m (flag.eval v) then -(z:Word (w.eval v)) else z):=by
  let t:=rows 0 m ((wide a last w d).rows v)
  have mid:=expanded a last w d v m z bound room src
  have next:(after w d).eval v=d.eval v+w.eval v:=rfl
  have val:=PermissionGaussianNegate.word (w.eval v) (d.eval v) (flag.eval v) ((after w d).eval v) t
    (z:Word (w.eval v)) (by rw [next]) (by omega) mid.2
  rw [show t (flag.eval v)=m (flag.eval v) from mid.1 _ fg] at val
  dsimp only;simp only [normalize,Family.rows,rows_append,PermissionGaussianNegate.printed,result_at]
  exact ⟨fun j hj=>(PermissionGaussianNegate.before _ _ _ _ _ j (by omega)).trans (mid.1 _ hj),val⟩
end Paper7.NativeDfsOrigin.Signed
#print axioms Paper7.NativeDfsOrigin.Signed.normalized
