import Paper7.OrdinaryMenuBoundaryFactors
import Paper7.OrdinaryMenuWholeWire

/-! Values in the actual working ring of the vertex records of the
positive-only layout. The table reads a signed clause using precisely
its own physically enumerated ports. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables
open LiteralFiles LiteralFiles.Layout NativePhysicalSlots OrdinaryMenuProbe NativeDfsControl.Files
open NativeDfsLeaf.RingFiles
open scoped Classical
abbrev Site (b : Bool) := Target.Places Physical.obj b
abbrev src (b : Bool) := Target.rawSites Physical.raw Physical.obj b
abbrev hit (b : Bool) := PortProgram.hit Physical.obj b
abbrev count {b : Bool} (v : Site b) := PortProgram.count Physical.obj b v
def every {b : Bool} (v : Site b) (x : List Bool) (d : Bool) : Prop :=
  ∀j:Fin (count v),SlotSpins.spin x j.val=d
def some_ (v : Site true) (x : List Bool) : Prop :=
  ∃j:Fin (count v),SlotSpins.spin x j.val=Endpoints.bit v.1.p (v.1.obj.edges (physical (hit true v) j))
def eqval (p q : Prop) [Decidable p] [Decidable q] : ℕ :=
  (if p then 1 else 0)+(if q then 1 else 0)
def row (v : Site true) (x : List Bool) : ℕ :=
  match v.1.kind (v.1.obj.lefts v.2) with
  | .copy => eqval (every v x false) (every v x true)
  | .clause => if some_ v x then 1 else 0
  | .free => 1
def column (v : Site false) (x : List Bool) : ℕ := eqval (every v x false) (every v x true)

private theorem hit_left (q:Target) (v:Fin q.v) (e:q.N.E):
    q.leftMask v (q.edges.symm e)=true ↔ q.N.left e=q.lefts v:=by
  unfold Target.leftMask
  rw [Equiv.apply_symm_apply,decide_eq_true_eq]
private theorem hit_right (q:Target) (v:Fin q.c) (e:q.N.E):
    q.rightMask v (q.edges.symm e)=true ↔ q.N.right e=q.rights v:=by
  unfold Target.rightMask
  rw [Equiv.apply_symm_apply,decide_eq_true_eq]
private theorem read_left (q:Target) (v:Fin q.v) (x:List Bool):
    (q.left v).table (fun j=>SlotSpins.spin x j.val)=q.π (q.N.lval (q.lefts v)
      (SlotSpins.read q.edges (q.leftMask v) x)):=rfl
private theorem read_right (q:Target) (v:Fin q.c) (x:List Bool):
    (q.right v).table (fun j=>SlotSpins.spin x j.val)=q.π (q.N.rval (q.rights v)
      (SlotSpins.read q.edges (q.rightMask v) x)):=rfl
private theorem scalar_name (v : Site true) (x : List Bool) :
    v.1.scalar (v.1.obj.lefts v.2) (SlotSpins.read v.1.obj.edges (hit true v) x)=row v x:=by
  let q:=v.1.obj
  let f:=hit true v
  let y:=SlotSpins.read q.edges f x
  let z:=q.lefts v.2
  have keeps (e:q.N.E) : f (q.edges.symm e)=true ↔ q.N.left e=z := hit_left q v.2 e
  have all_ (b:Bool) : v.1.all_ z y b ↔ every v x b :=
    (forall_congr' (fun e=>imp_congr_left (keeps e).symm)).trans (SlotSpins.all_ q.edges f x b)
  have yes : v.1.matched z y ↔ some_ v x :=
    (exists_congr (fun e=>and_congr_left' (keeps e).symm)).trans
      (SlotSpins.any_ q.edges f x (Endpoints.bit v.1.p))
  change v.1.scalar z y=row v x
  unfold scalar row
  rw [all_ false,all_ true,yes]
  rfl

private theorem same_sum {p q r s:Prop} (dp:Decidable p) (dq:Decidable q) (dr:Decidable r) (ds:Decidable s)
    (pr:p↔r) (qs:q↔s):@eqval p q dp dq=@eqval r s dr ds:=by
  cases propext pr
  cases propext qs
  cases Subsingleton.elim dp dr
  cases Subsingleton.elim dq ds
  rfl
private theorem pair_cast (A B:Type) [Semiring A] [Semiring B] (f:A→+*B) (u v:Bool):
    f (if u=v then 1 else 0)=(eqval (u=false ∧ v=false) (u=true ∧ v=true):B):=by
  cases u <;>cases v <;>simp [eqval]
private theorem column_name (v : Site false) (x : List Bool) :
    let y:=SlotSpins.read v.1.obj.edges (hit false v) x
    let z:=v.1.obj.rights v.2
    column v x=eqval (y (v.1.mate z false)=false ∧ y (v.1.mate z true)=false)
      (y (v.1.mate z false)=true ∧ y (v.1.mate z true)=true):=by
  let q:=v.1.obj
  let f:=hit false v
  let y:=SlotSpins.read q.edges f x
  let z:=q.rights v.2
  have keeps (e:q.N.E) : f (q.edges.symm e)=true ↔ q.N.right e=z := hit_right q v.2 e
  have all_ (b:Bool) : every v x b ↔ y (v.1.mate z false)=b ∧ y (v.1.mate z true)=b :=
    (SlotSpins.all_ q.edges f x b).symm.trans
      ((forall_congr' (fun e=>imp_congr_left (keeps e))).trans (right_all v.1 z y b))
  exact same_sum _ _ _ _ (all_ false) (all_ true)

set_option maxHeartbeats 650000 in
theorem left_table (v : Site true) (x : List Bool) :
    (v.1.obj.left v.2).table (fun j=>SlotSpins.spin x j.val)=(row v x:Element v.1.d.s v.1.d.w v.1.d.ell) := by
  let q:=v.1.obj
  let y:=SlotSpins.read q.edges (hit true v) x
  let z:=q.lefts v.2
  have h: q.N.lval z y=(row v x:NativeDfsActive.History.Integral q.s q.ell):=
    (left_value v.1 z y).trans (congrArg Nat.cast (scalar_name v x))
  exact (read_left q v.2 x).trans ((congrArg q.π h).trans (map_natCast q.π _))
set_option maxHeartbeats 650000 in
theorem right_table (v : Site false) (x : List Bool) :
    (v.1.obj.right v.2).table (fun j=>SlotSpins.spin x j.val)=(column v x:Element v.1.d.s v.1.d.w v.1.d.ell) := by
  let q:=v.1.obj
  let y:=SlotSpins.read q.edges (hit false v) x
  let z:=q.rights v.2
  exact (read_right q v.2 x).trans ((congrArg q.π (right_value v.1 z y)).trans
    ((pair_cast _ _ q.π (y (v.1.mate z false)) (y (v.1.mate z true))).trans
      (congrArg Nat.cast (column_name v x).symm)))

theorem address (n : Physical) (v : n.obj.N.V) :
    n.kind v=byID n.p.n (s0 n.p) (n.obj.lefts.symm v).val := by
  rcases v with (j|j)|⟨u,b⟩
  · change Kind.copy=byID _ _ j.val
    rw [byID,if_pos j.isLt]
  · change Kind.clause=byID _ _ (n.p.n+j.val)
    rw [byID,if_neg (by omega),if_pos (show n.p.n+j.val<s0 n.p from Nat.add_lt_add_left j.isLt n.p.n)]
  · let i:=((data_ n.p).added.name.symm u).val
    have idx : (n.obj.lefts.symm (.inr (u,b))).val=s0 n.p+(b.toNat+2*i) := by
      change ((Endpoints.rowOrder n.p).name.symm (.inr (u,b))).val=_
      rw [Order.inRight,Order.prodBit]
      rfl
    rw [idx]
    change (if b then Kind.clause else .free)=_
    have lower : n.p.n≤s0 n.p:=Nat.le_add_right _ _
    cases b <;>simp only [Bool.toNat_false,Bool.toNat_true,if_true] <;>
      unfold byID <;>split_ifs <;>first | rfl | omega

def tag (v : Site true) : Kind := v.1.kind (v.1.obj.lefts v.2)
theorem public_tag (v : Site true) : tag v=byID v.1.p.n (s0 v.1.p) v.2.val := by
  rw [tag,address]
  exact congrArg (fun j=>byID v.1.p.n (s0 v.1.p) j.val) (v.1.obj.lefts.symm_apply_apply v.2)

end Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables.left_table
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables.right_table
#print axioms Paper7.OrdinaryMenuPublic.Boundary.Literal.Physical.Tables.public_tag
