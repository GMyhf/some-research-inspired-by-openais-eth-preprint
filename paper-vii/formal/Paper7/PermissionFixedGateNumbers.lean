import Paper7.PermissionFixedBinaryRows
import Paper7.CircuitLanguageExactWidthCNFPackets

/-! The actual record fields of the named circuit determine every
single-namespace CNF variable and sign in its four-row gate packet. -/
namespace Paper7.PermissionFixedGateNumbers
open DefinitionalCNF SharedCircuit CircuitEncoding CircuitLanguages.Preparation
open CountCompiler.GateCNF ExplicitGate PermissionFixedBinaryRows
def abs_ (w:ℕ):Name→ℕ:=Sum.elim id (w+·)
def path (w i a:ℕ):=if a<w then a else w+(i+1+(a-w))
def truth (o:Record) (x y:Bool):Bool:=if o.t then truth2 o x y else if o.u then (if x then o.b else o.a) else o.a
def pairs:List (Bool×Bool):=[(false,false),(false,true),(true,false),(true,true)]
def group_ (w i:ℕ) (o:Record):CNF ℕ:=pairs.map (fun z=>[(path w i o.x,!z.1),(path w i o.y,!z.2),(w+i,truth o z.1 z.2)])
def zeroInput {w:ℕ} (hw:0<w):Fin w:=⟨0,hw⟩
theorem routes (w i a:ℕ):abs_ w (route w (i+1) a)=path w i a:=by unfold route path;split <;> rfl
theorem packet_ {w n:ℕ} (hw:0<w) (i:ℕ) (g:Op (Fin w) n):
    rename (abs_ w) (CountCompiler.GateCNF.group w i (describe (binary (zeroInput hw) g)))=group_ w i (describe g):=by
  cases g with
  | constant b=>simp [PermissionFixedBinaryRows.binary,describe,group,group_,rename,pairs,truth,truth2,zeroInput,Code.address,abs_];exact routes ..
  | unary f a=>simp [PermissionFixedBinaryRows.binary,describe,group,group_,rename,pairs,truth,truth2,zeroInput,Code.address,abs_];exact ⟨routes ..,routes ..⟩
  | binary f a b=>simp [PermissionFixedBinaryRows.binary,describe,group,group_,rename,pairs,truth,truth2,abs_];exact ⟨routes ..,routes ..⟩
def body_ (w:ℕ):{n:ℕ}→Program (Op (Fin w)) n→ℕ→CNF ℕ
  | _,.empty,_=>[] | _,.push p o,i=>body_ w p (i+1)++group_ w i (describe o)
theorem groups {w n:ℕ} (hw:0<w) (p:Program (Op (Fin w)) n) (i:ℕ):
    rename (abs_ w) (CountCompiler.GateCNF.body (table (zeroInput hw) p) i)=body_ w p i:=by
  induction p generalizing i with
  | empty=>rfl
  | push p op ih=>
    change rename _ ((CountCompiler.GateCNF.body _ (i+1))++CountCompiler.GateCNF.group w i _) =_
    rw [show ∀A B:CNF Name,rename (abs_ w) (A++B)=rename (abs_ w) A++rename (abs_ w) B from fun _ _=>List.map_append,ih,packet_];rfl
theorem mapped {w:ℕ} (hw:0<w) (c:Circuit (Fin w)):
    rename (Fin.val∘finSumFinEquiv) (CircuitEncoding.formula (circuit (zeroInput hw) c))=
      body_ w c.table 0++[[(Code.address c.output,true)]]:=by
  have vars:(Fin.val∘finSumFinEquiv:Wire (Fin w) c.gates→ℕ)=abs_ w∘indexName:=by funext z;cases z <;>rfl
  have join {A:Type} (F:CNF A) (u:A→Name):rename (abs_ w∘u) F=rename (abs_ w) (rename u F):=by simp [rename,List.map_map,Function.comp_def]
  change rename (Fin.val∘finSumFinEquiv:Wire (Fin w) c.gates→ℕ) _=_
  rw [vars,join];apply (congrArg (rename (abs_ w)) (selected (circuit (zeroInput hw) c))).trans;change rename _ (_++_) =_
  rw [show ∀A B:CNF Name,rename (abs_ w) (A++B)=rename (abs_ w) A++rename (abs_ w) B from fun _ _=>List.map_append]
  change rename _ (CountCompiler.GateCNF.body (table (zeroInput hw) c.table) 0)++[[(abs_ w (route w 0 (Code.address c.output)),true)]]=_
  rw [groups,routed];cases c.output <;> simp [abs_,CountCompiler.GateCNF.named,Code.address]

#print axioms mapped
end Paper7.PermissionFixedGateNumbers
