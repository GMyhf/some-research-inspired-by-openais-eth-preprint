import Paper7.NativeDfsMaskedSeed

/-! The complete legal-address machine has five numerical inputs and
starts with empty working memory. The first round derives the immutable
weights. Each later round executes a concrete frame operation. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime
open Bank Micro Hardware NativeDfsControl NativeGraphTable NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree PermissionBareRecordRelation

def input (B L R n m:ℕ):Fin 5→ℕ:=![B,L,R,n,m]
def slots (B r:ℕ):ℕ:=B*(2*r)
def radix (B r n m:ℕ):ℕ:=slots B r*n+n+m+4
def D:Term 5:=((Term.var 0).times ((Term.constant 2).times (.var 2))).times (.var 3)
def Q:Term 5:=((D.plus (.var 3)).plus (.var 4)).plus (.constant 4)
def N:Term 5:=R Q Q

theorem D_eq (B L r n m:ℕ):D.eval (input B L r n m)=slots B r*n:=by
  simp only [D,Term.times_value];rfl
theorem Q_eq (B L r n m:ℕ):Q.eval (input B L r n m)=radix B r n m:=by
  simp only [Q,Term.plus,Term.eval,Bin.eval,D_eq];rfl
theorem N_eq (B L r n m:ℕ):N.eval (input B L r n m)=size (radix B r n m):=by
  rw [N,R_value,Q_eq];rfl

def staticWeights (tag:Fin E→Class a) (d:Fin a) (n:ℕ):List ℕ:=
  weights (on (symbols (labels tag) d) d.val) n
theorem length_static (tag:Fin E→Class a) (d:Fin a) (n:ℕ):
    (staticWeights tag d n).length=slots (packets tag) (2^d.val)*n:=by
  change (List.ofFn _).length=_;rw [List.length_ofFn];simp only [slots,pow_succ,Nat.mul_comm (2^d.val) 2]

def initial (B L r n m q a:Term k):Rel k:=
  .or (eqv a (.constant 1)) (.or (static_ B L r n q a) (cells q (.constant 0) n m (.constant 0) a))
theorem initialMeaning (B L r n m q a:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (cap:ℕ)
    (tag:Fin E→Class ar) (d:Fin ar) (pk:B.eval v=packets tag)
    (wd:L.eval v=2^ar) (rd:r.eval v=2^d.val):
    (initial B L r n m q a).holds v ram cap↔image (q.eval v) (staticWeights tag d (n.eval v))
      (pushRoot (n.eval v) (m.eval v)) (a.eval v):=by
  simp only [initial,Rel.holds,eqv_value,statics _ _ _ _ _ _ _ _ _ tag d pk wd rd,cells_value,
    Term.eval,image,pushRoot,frames,List.length_cons,List.length_nil,or_false,staticWeights]

def line:Rel 6:=
  let a:Term 6:=.var 5
  .or (eqv a N.up) (either (.read N.up) (limit N.up (Seed.renamed D.up Q.up a))
    (initial (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) Q.up a))
def program:Family 5:=cycle (one N) line

theorem row (tag:Fin E→Class ar) (d:Fin ar) (n m a:ℕ) (ram:ℤ→Bool)
    (fit:a≤size (radix (packets tag) (2^d.val) n m)):
    let B:=packets tag;let r:=2^d.val;let v:=input B (2^ar) r n m;let q:=radix B r n m;let cap:=size q
    rows 0 ram (program.rows v) a=true↔a=cap ∨
      if ram cap=true then transition q (slots B r*n) (readAt cap ram) a
      else image q (staticWeights tag d n) (pushRoot n m) a:=by
  let B:=packets tag;let r:=2^d.val;let v:=input B (2^ar) r n m;let q:=radix B r n m
  have cap:(one N).eval v=size q+1:=by change N.eval v+1=_;rw [N_eq]
  let i:Fin ((one N).eval v):=⟨a,by rw [cap];exact Nat.lt_succ_of_le fit⟩
  apply (update (one N) line v ram i).trans
  have room:N.up.eval (extend v i.val)≤(one N).eval v:=by rw [Term.lifted,cap,N_eq];exact Nat.le_succ _
  have init:=initialMeaning (k:=6) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) Q.up (.var 5)
    (extend v i.val) ram ((one N).eval v) tag d rfl rfl rfl
  simp only [line,Rel.holds,eqv_value,either_holds,init]
  rw [limited (Seed.renamed D.up Q.up (.var 5)) N.up (extend v i.val) ram _ room,Seed.renamedMeaning]
  simp only [Term.lifted,cap,q,v,N_eq,D_eq,Q_eq,Nat.lt_succ_self,true_and]
  rfl

theorem root_ok (tag:Fin E→Class a) (d:Fin a) (n m:ℕ):
    Fits (radix (packets tag) (2^d.val) n m) (staticWeights tag d n) (pushRoot n m):=by
  apply root_fit
  · rw [length_static];unfold radix;omega
  · intro w hw;obtain ⟨i,eq⟩:=List.mem_ofFn.mp hw
    have H:=bound (on (symbols (labels tag) d) d.val) n i
    change weight _ i=w at eq;rw [eq] at H;unfold radix;omega
  · unfold radix;omega
  · unfold radix;omega
end Paper7.NativeDfsBudget.Masked.Runtime
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.row
