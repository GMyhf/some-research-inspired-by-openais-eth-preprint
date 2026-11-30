import Paper7.AlgebraPermissionRightMarkerFactor
import Paper7.AlgebraPermissionRightModulus

/-! The Pascal modulus and the signed marker are generated in one
ordinary program. All earlier data and the positive modulus itself
remain available after the expression has been executed. -/
namespace Paper7.PermissionRightMarkerWord
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  PermissionWordExpression PermissionRightMarkerFactor
def key (q L base:Term n) (i:Bool):Term n:=if i then PermissionRightModulus.one_ q L base else PermissionRightModulus.output q L base
def block (q L base:Term n):Block n:=expr.build (PermissionUniversalPascal.inc q) (key q L base) (PermissionRightModulus.final_ q L base)
def family (q L base:Term n):Family n:=.seq (PermissionRightModulus.family q L base) (block q L base).code
def output (q L base:Term n):=(block q L base).address
def finish_ (q L base:Term n):=(block q L base).stop

theorem value (q L base:Term n) (v:Fin n→ℕ) (m:ℤ→Bool) (a:ℕ) (mesh:L.eval v=2^a):
    let W:=q.eval v+1;let t:=rows 0 m ((family q L base).rows v)
    (∀i:ℕ,i<base.eval v→t i=m i) ∧
    view t ((PermissionRightModulus.output q L base).eval v) W=encode W ((PermissionUniversalDecode.modulus a:ℕ):Word W) ∧
    view t ((output q L base).eval v) W=encode W (marker a:Word W):=by
  let W:=q.eval v+1;let b:=base.eval v;let o:=(PermissionRightModulus.output q L base).eval v
  let unit:=(PermissionRightModulus.one_ q L base).eval v;let d:=(PermissionRightModulus.final_ q L base).eval v
  let u:=rows 0 m ((PermissionRightModulus.family q L base).rows v)
  let x:Bool→Word W:=fun i=>if i then 1 else (PermissionUniversalDecode.modulus a:Word W)
  obtain ⟨old,mod_,one_⟩:=PermissionRightModulus.data q L base v m a mesh
  have ob:b≤o:=Nat.le_add_right ..
  have bounds:o+W≤unit ∧ unit+W=d:=⟨Nat.le_succ _,rfl⟩
  have fit (i:Bool):(key q L base i).eval v+W≤d:=by cases i with
                                                      | false=>change o+W≤d;omega
                                                      | true=>exact bounds.2.le
  have bits (i:Bool):view u ((key q L base i).eval v) W=encode W (x i):=by cases i <;> first | exact mod_ | exact one_
  have run:=computed expr (PermissionUniversalPascal.inc q) (key q L base) (PermissionRightModulus.final_ q L base) v u x fit bits
  dsimp only;rw [family,Family.rows,rows_append]
  exact ⟨fun i hi=>(run.1 i (by change i<d;omega)).trans (old i hi),
    (below_view u _ d o W run.1 (by omega)).trans mod_,run.2.trans (congrArg (encode W) (mapped (R:=Word W) a))⟩

theorem layout (q L base:Term n) (v:Fin n→ℕ):
    let W:=q.eval v+1
    base.eval v≤(PermissionRightModulus.output q L base).eval v ∧
    (PermissionRightModulus.output q L base).eval v+W≤(output q L base).eval v ∧
    (output q L base).eval v+W≤(finish_ q L base).eval v:=by
  have ord:=ordered expr (PermissionUniversalPascal.inc q) (key q L base) (PermissionRightModulus.final_ q L base) v
  let o:=(PermissionRightModulus.output q L base).eval v;let W:=q.eval v+1
  have h:o+W≤(PermissionRightModulus.final_ q L base).eval v:=by change o+W≤o+W+1+W;omega
  exact ⟨Nat.le_add_right ..,h.trans ord.1,ord.2⟩

#print axioms value
end Paper7.PermissionRightMarkerWord
