import Paper7.AlgebraPermissionRightFile
import Paper7.AlgebraPermissionTransferReturnedWord

/-! Compute the original binomial modulus at any requested word
width in fresh RAM, as well as a genuine word containing one. Both
are available to later signed-marker arithmetic without extra input. -/
namespace Paper7.PermissionRightModulus
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  PermissionUniversalPascal
def args (q L:Term n):Fin 3→Term n:=![q,L.minus (.constant 1),L]
def offset (q L:Term n):=(address q (L.minus (.constant 1)) (inc L) (.constant 0)).plus (inc q)
def output (q L base:Term n):=base.plus (offset q L)
def flag (q L base:Term n):=(output q L base).plus (inc q)
def one_ (q L base:Term n):=inc (flag q L base)
def final_ (q L base:Term n):=(one_ q L base).plus (inc q)
def family (q L base:Term n):Family n:=.seq (Family.Window.place PermissionUniversalPascal.family (args q L) base)
  (PermissionTransferReturnedWord.seedT (inc q) (flag q L base))

theorem data (q L base:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (a:ℕ) (mesh:L.eval v=2^a):
    let W:=(inc q).eval v;let s:=rows 0 m ((family q L base).rows v)
    (∀i:ℕ,i<base.eval v→s i=m i) ∧
      view s ((output q L base).eval v) W=encode W ((PermissionUniversalDecode.modulus a:ℕ):Word W) ∧
      view s ((one_ q L base).eval v) W=encode W (1:Word W):=by
  let Q:=q.eval v;let P:=2^a;let W:=Q+1;let b:=base.eval v
  let t:=rows 0 m ((Family.Window.place PermissionUniversalPascal.family (args q L) base).rows v)
  let old:=fun z:ℤ=>m ((b:ℤ)+z)
  let D:=scratch Q (P-1) P+W
  have exact_:=Family.Window.run_exact PermissionUniversalPascal.family (args q L) base v m old (fun i=>by
    change m (b+i:ℕ)=m ((b:ℤ)+i);rw [Nat.cast_add])
  have values:Family.Window.args (args q L) v=![Q,P-1,P]:=by
    funext i;fin_cases i
    · rfl
    · exact congrArg (·-1) mesh
    · exact mesh
  have ofval:(offset q L).eval v=D:=by
    simp only [offset,Term.plus,Term.eval,Bin.eval,address_eval,inc_eval,Term.minus,mesh];rfl
  have stored:view t (b+D) W=BitStream.low W (PermissionUniversalDecode.modulus a) []:=by
    let mid:=rows 0 old (PermissionUniversalPascal.family.rows (Family.Window.args (args q L) v))
    have mv:view t (b+D) W=view mid D W:=by
      rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
      rw [Nat.add_assoc];exact exact_.1 _
    rw [mv];unfold mid;rw [values,PermissionUniversalPascal.family,Family.rows,public_rows,final_rows]
    refine (PermissionUniversalPascal.output Q (P-1) P old).trans (congrArg (fun i:ℕ=>BitStream.low W i []) ?_)
    change (P+(P-1)).choose P+1=(2^(a+1)-1).choose P+1
    rw [pow_succ];have z:0<P:=Nat.two_pow_pos a;congr 2;change P+(P-1)=P*2-1;omega
  have out_:(output q L base).eval v=b+D:=by change b+(offset q L).eval v=_;rw [ofval]
  have flag_:(flag q L base).eval v=(b+D)+W:=congrArg (·+W) out_
  have unit: (one_ q L base).eval v=(b+D)+W+1:=congrArg (·+1) flag_
  let s:=rows 0 t (PermissionTransferReturnedWord.seed W (b+D+W))
  have ready:=PermissionTransferReturnedWord.ready W (b+D+W) t
  dsimp only;rw [family,Family.rows,rows_append,PermissionTransferReturnedWord.seeded,out_,flag_,unit]
  exact ⟨fun i hi=>(ready.1 i (by change i<b at hi;omega)).trans (exact_.2 i hi),
    (below_view t s (b+D+W) (b+D) W ready.1 le_rfl).trans (stored.trans (encode_cast W _).symm),ready.2⟩

#print axioms data
end Paper7.PermissionRightModulus
