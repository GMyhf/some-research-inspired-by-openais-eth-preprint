import Paper7.OrdinaryMenuLocalLogic
import Paper7.OrdinaryMenuVertexScopes

/-! Interpret a vertex table on exactly its physically enumerated incident
slots. The two ends of every right-hand subdivision are distinct, and a
left-hand variable of degree zero contributes two. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open NativeNetwork NativePackets SourceSeats SourceHost SourceFormula SourceFilling MarkerHost
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original NativePhysicalSlots
open OrdinaryMenuProbe NativeDfsControl NativeDfsControl.Files
open scoped Classical
attribute [local irreducible] PermissionModulusLift.lifted
def mate(q:Layout):q.graph.W→Bool→q.graph.E
  | .inl (.inl p),b => .inl (.inl (p,b))
  | .inl (.inr p),b => .inl (.inr (p,b))
  | .inr p,b => .inr (p,b)
theorem right_mate(q:Layout)(v:q.graph.W)(b:Bool):q.graph.right (q.mate v b)=v:=by
  rcases v with (p|p)|p <;>rfl
theorem right_only(q:Layout)(e:q.graph.E):∃b,e=q.mate (q.graph.right e) b:=by
  rcases e with (⟨p,b⟩|⟨p,b⟩)|⟨p,b⟩ <;>exact ⟨b,rfl⟩
theorem right_value(n:Native)(v:n.l.graph.W)(y:n.l.graph.E→Bool):
    n.q.N.rval v y=if y (n.l.mate v false)=y (n.l.mate v true) then (1:Integral n.d.s n.d.ell) else 0:=by
  rcases v with (p|p)|p <;>rfl
theorem right_all(q:Layout)(v:q.graph.W)(y:q.graph.E→Bool)(b:Bool):
    (∀e,q.graph.right e=v→y e=b) ↔ y (q.mate v false)=b ∧ y (q.mate v true)=b:=by
  constructor
  · intro h;exact ⟨h _ (right_mate q v false),h _ (right_mate q v true)⟩
  · rintro ⟨h,k⟩ e same;obtain ⟨z,eq_⟩:=right_only q e;rw [same] at eq_
    rw [eq_];cases z <;>assumption
namespace Native.Scopes
def spin (x:Files.Word)(j:ℕ):Bool:=x[j]?.getD false
def on_ (n:Native)(hit:Fin n.q.m→Bool)(x:Files.Word)(e:n.q.N.E):Bool:=
  let i:=n.q.edges.symm e
  if h:hit i then spin x (ordinal hit i h).val else false
theorem pointed(n:Native)(hit:Fin n.q.m→Bool)(x:Files.Word)(i:Fin n.q.m)(h:hit i=true):
    on_ n hit x (n.q.edges i)=spin x (ordinal hit i h).val:=
  SlotSpins.pointed n.q.edges hit x i h
theorem selected(n:Native)(hit:Fin n.q.m→Bool)(x:Files.Word)(j:Fin (slots hit).length):
    on_ n hit x (n.q.edges (NativePhysicalSlots.physical hit j))=spin x j.val:=
  SlotSpins.selected n.q.edges hit x j
theorem universal(n:Native)(hit:Fin n.q.m→Bool)(x:Files.Word)(b:Bool):
    (∀e,hit (n.q.edges.symm e)=true → on_ n hit x e=b) ↔ ∀j:Fin (slots hit).length,spin x j.val=b:=
  SlotSpins.all_ n.q.edges hit x b
theorem existential(n:Native)(hit:Fin n.q.m→Bool)(x:Files.Word)(sign_:n.q.N.E→Bool):
    (∃e,hit (n.q.edges.symm e)=true ∧ on_ n hit x e=sign_ e) ↔
      ∃j:Fin (slots hit).length,spin x j.val=sign_ (n.q.edges (NativePhysicalSlots.physical hit j)):=
  SlotSpins.any_ n.q.edges hit x sign_

def every {b:Bool}(u:Sites b)(x:Files.Word)(c:Bool):Prop:=∀j:Fin (count u),spin x j.val=c
def yesLit(u:Sites true)(x:Files.Word):Prop:=∃j:Fin (count u),spin x j.val=
    u.1.l.sign (u.1.q.edges (NativePhysicalSlots.physical (active_ true u) j))
def eqval(p q:Prop)[Decidable p][Decidable q]:ℕ:=(if p then 1 else 0)+(if q then 1 else 0)
def rowval(u:Sites true)(x:Files.Word):ℕ:=match u.1.l.kind (u.1.q.lefts u.2) with
  | .copy => eqval (every u x false) (every u x true)
  | .clause => if yesLit u x then 1 else 0
  | .free => 1
def colval(u:Sites false)(x:Files.Word):ℕ:=eqval (every u x false) (every u x true)
private theorem left_read (q:Target) (v:Fin q.v) (x:Files.Word):
    (q.left v).table (fun j=>spin x j.val)=q.π (q.N.lval (q.lefts v) (SlotSpins.read q.edges (q.leftMask v) x)):=rfl
private theorem right_read (q:Target) (v:Fin q.c) (x:Files.Word):
    (q.right v).table (fun j=>spin x j.val)=q.π (q.N.rval (q.rights v) (SlotSpins.read q.edges (q.rightMask v) x)):=rfl
private theorem row_name (u:Sites true) (x:Files.Word) :
    u.1.l.localValue (u.1.q.lefts u.2) (on_ u.1 (active_ true u) x)=rowval u x:=by
  let n:=u.1
  let f:=active_ true u
  let z:=on_ n f x
  let v:=n.q.lefts u.2
  have hit(e:n.q.N.E):f (n.q.edges.symm e)=true ↔ n.q.N.left e=v:=by
    change decide (n.q.N.left (n.q.edges (n.q.edges.symm e))=v)=true ↔ n.q.N.left e=v
    rw [Equiv.apply_symm_apply,decide_eq_true_eq]
  have all_(b:Bool):n.l.all_ v z b ↔ every u x b:=
    (forall_congr' (fun e=>imp_congr_left (hit e).symm)).trans (universal n f x b)
  have some_:n.l.satisfied v z ↔ yesLit u x:=
    (exists_congr (fun e=>and_congr_left' (hit e).symm)).trans (existential n f x n.l.sign)
  change n.l.localValue v z=rowval u x
  unfold localValue rowval
  rw [all_ false,all_ true,some_]
  rfl

private theorem same_eqval {p q r s:Prop} (dp:Decidable p) (dq:Decidable q) (dr:Decidable r) (ds:Decidable s) (pr:p↔r) (qs:q↔s):
    @eqval p q dp dq=@eqval r s dr ds:=by
  cases propext pr
  cases propext qs
  cases Subsingleton.elim dp dr
  cases Subsingleton.elim dq ds
  rfl

private theorem right_natural (A B:Type) [Semiring A] [Semiring B] (f:A→+*B) (u v:Bool):
    f (if u=v then 1 else 0)=(eqval (u=false ∧ v=false) (u=true ∧ v=true):B):=by
  cases u <;>cases v <;>simp [eqval]

private theorem col_name (u:Sites false) (x:Files.Word):
    let n:=u.1
    let z:=on_ n (active_ false u) x
    let v:=n.q.rights u.2
    colval u x=eqval (z (n.l.mate v false)=false ∧ z (n.l.mate v true)=false)
      (z (n.l.mate v false)=true ∧ z (n.l.mate v true)=true):=by
  let n:=u.1
  let f:=active_ false u
  let z:=on_ n f x
  let v:=n.q.rights u.2
  have hit(e:n.q.N.E):f (n.q.edges.symm e)=true ↔ n.q.N.right e=v:=by
    change decide (n.q.N.right (n.q.edges (n.q.edges.symm e))=v)=true ↔ n.q.N.right e=v
    rw [Equiv.apply_symm_apply,decide_eq_true_eq]
  have all_(b:Bool):every u x b ↔ z (n.l.mate v false)=b ∧ z (n.l.mate v true)=b:=
    (universal n f x b).symm.trans ((forall_congr' (fun e=>imp_congr_left (hit e))).trans (right_all n.l v z b))
  exact same_eqval _ _ _ _ (all_ false) (all_ true)

def tableNumber (v:OrdinaryMenuProbe.Vertex) (x:Files.Word) (a:ℕ) : Prop :=
  v.table (fun j=>spin x j.val)=(a:NativeDfsLeaf.RingFiles.Element v.s v.w v.ell)

private theorem read_left_number (q:Target) (v:Fin q.v) (x:Files.Word) (a:ℕ)
    (h:q.N.lval (q.lefts v) (SlotSpins.read q.edges (q.leftMask v) x)=(a:Integral q.s q.ell)):
    tableNumber (q.left v) x a:=
  (left_read q v x).trans ((congrArg q.π h).trans (map_natCast q.π a))

private theorem read_right_number (q:Target) (v:Fin q.c) (x:Files.Word) (lo hi:Bool) (a:ℕ)
    (h:q.N.rval (q.rights v) (SlotSpins.read q.edges (q.rightMask v) x)=if lo=hi then 1 else 0)
    (count_:a=eqval (lo=false ∧ hi=false) (lo=true ∧ hi=true)):
    tableNumber (q.right v) x a:=
  (right_read q v x).trans ((congrArg q.π h).trans ((right_natural _ _ q.π lo hi).trans
    (congrArg (Nat.cast:ℕ→NativeDfsLeaf.RingFiles.Element q.s q.w q.ell) count_.symm)))

attribute [local irreducible] tableNumber

set_option maxHeartbeats 650000 in
theorem left_table(u:Sites true)(x:Files.Word):
    tableNumber (u.1.q.left u.2) x (rowval u x):=by
  let n:=u.1
  let z:=on_ n (active_ true u) x
  let v:=n.q.lefts u.2
  apply read_left_number n.q u.2 x
  exact (left_value n v z).trans (congrArg (Nat.cast:ℕ→Integral n.d.s n.d.ell) (row_name u x))

set_option maxHeartbeats 650000 in
theorem right_table(u:Sites false)(x:Files.Word):
    tableNumber (u.1.q.right u.2) x (colval u x):=by
  let n:=u.1
  let z:=on_ n (active_ false u) x
  let v:=n.q.rights u.2
  exact read_right_number n.q u.2 x (z (n.l.mate v false)) (z (n.l.mate v true)) (colval u x)
    (right_value n v z) (col_name u x)
end Native.Scopes
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.left_table
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.right_table
